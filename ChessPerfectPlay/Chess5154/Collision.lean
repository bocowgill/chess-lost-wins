module

public import ChessPerfectPlay.Chess5154.Entitlement
public import ChessPerfectPlay.Chess5154.ReplyPair

@[expose] public section

/-!
# A forbidden intersection of opposing winning continuations

Compare the real winner's army in one game with the real defender's
in the other. The actual histories and clocks need not match. If
turns differ, one winner could move for the other defender. The only
possible escape, once castling rights are included in the appropriate
directions, is that every winning move takes en passant on a target
that differs in the two games.
-/

namespace Chess.Comparison

open Mirror

/-- Each actual winner has at most its counterpart's rights. -/
structure Covers (c : Color) (p q : Position) : Prop where
  board : p.board = Mirror.board q.board
  left : Sub c p.castlingRights (rights q.castlingRights)
  right : Sub c q.castlingRights (rights p.castlingRights)

variable {p q : Position} {c : Color} {g h : Game} {m : Ply}

theorem Covers.flip (a : Covers c p q) : Covers c q p :=
  ⟨by rw [a.board,board_board],a.right,a.left⟩

theorem cover (c : Color) (a : Tandem.Facing g h) : Covers c g.current h.current := by
  refine ⟨a.1,?_,?_⟩
  · rw [a.2]; exact Sub.refl _ _
  rw [a.flip.2]; exact Sub.refl _ _

theorem Covers.play (a : Covers c p q) (u : p.turn = c) (v : q.turn ≠ c)
    (leg : IsLegalPly p m) (ok : Allowed p (pos q) m) :
    IsLegalPly q (mv m) ∧ Covers c (applyPly p m) (applyPly q (mv m)) ∧
    (applyPly q (mv m)).enPassantTarget = (pos (applyPly p m)).enPassantTarget := by
  have t : p.turn = (pos q).turn := u.trans (Color.other_of_ne v).symm
  have l : Sub p.turn p.castlingRights (pos q).castlingRights := u.symm ▸ a.left
  have b : p.board = (pos q).board := a.board
  obtain ⟨legal,eq,ep⟩ := copy b t l leg ok
  have act : IsLegalPly q (mv m) := by simpa using (Mirror.legal.mpr legal)
  refine ⟨act,⟨?_,?_,?_⟩,?_⟩
  · change (applyPly p m).board = (pos (applyPly q (mv m))).board
    rw [←Mirror.next,mv_mv]
    exact eq
  · change Sub c _ (pos (applyPly q (mv m))).castlingRights
    rw [←Mirror.next,mv_mv]
    exact Sub.next (q := pos q) a.left b _
  · change Sub c _ (pos (applyPly p m)).castlingRights
    rw [←Mirror.next]
    exact Sub.next (q := pos p) a.right a.flip.board _
  change (applyPly p m).enPassantTarget = (applyPly (pos q) m).enPassantTarget at ep
  rw [←mv_mv m,Mirror.next] at ep
  rw [mv_mv] at ep
  rw [←pos_pos (applyPly q _)]
  simp only [pos,ep]

structure Collision (c : Color) (g h : Game) : Prop where
  reach : Reachable g
  other : Reachable h
  win : WinsFrom c g
  loss : WinsFrom c h
  turn : g.current.turn = c
  away : h.current.turn ≠ c
  covers : Covers c g.current h.current

theorem Collision.exchange (a : Collision c g h) (leg : IsLegalAction g (.play m))
    (move : WinsFrom c (g.play m)) (ok : Allowed g.current (pos h.current) m) :
    Collision c (h.play (mv m)) (g.play m) ∧
    (h.play (mv m)).current.enPassantTarget = (pos (g.play m).current).enPassantTarget := by
  obtain ⟨reply,next,ep⟩ := a.covers.play a.turn a.away leg.2 ok
  have live := a.loss.live fun mat ↦ mat.2 ⟨_,reply⟩
  exact ⟨⟨a.other.play ⟨live,reply⟩,a.reach.play leg,a.loss.reply a.away reply,move,
    Color.other_of_ne a.away,(by rw [Shadow.turn_after,a.turn]; exact Color.other_ne _),
    next.flip⟩,ep⟩

theorem Collision.impossible {g h : Game} (a : Collision c g h)
    (ep : g.current.enPassantTarget = (pos h.current).enPassantTarget) : False := by
  obtain ⟨m,act,yes⟩ := a.win.choose a.turn
  obtain ⟨next,same⟩ := a.exchange act yes (fun _ ↦ ep)
  exact Collision.impossible next same
termination_by 38100 - (g.previous.length + h.previous.length)
decreasing_by
  have l := next.reach.budget
  have r := next.other.budget
  simp only [Game.play,List.length_cons] at l r ⊢
  omega

theorem Collision.forced (a : Collision c g h) (leg : IsLegalAction g (.play m))
    (move : WinsFrom c (g.play m)) :
    Uses g.current m ∧ g.current.enPassantTarget ≠ (pos h.current).enPassantTarget := by
  have no : ¬Allowed g.current (pos h.current) m := fun ok ↦
    (a.exchange leg move ok).1.impossible (a.exchange leg move ok).2
  unfold Allowed at no
  exact Classical.not_imp.mp no

theorem Collision.target (a : Collision c g h) : g.current.enPassantTarget ≠ none := by
  obtain ⟨_,leg,yes⟩ := a.win.choose a.turn
  obtain ⟨⟨_,_,used⟩,_⟩ := a.forced leg yes
  rw [used.2.2.1]; simp

end Chess.Comparison
