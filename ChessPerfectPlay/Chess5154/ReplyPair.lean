module

public import ChessPerfectPlay.Chess5154.Rejoin
public import ChessPerfectPlay.Chess5154.DuelEnd

@[expose] public section

/-!
# Arbitrary repairs on two actual games

Use the actual color and actual move coordinates on each game.
The mirror only changes the coordinate system of the comparison.
No assumption of equal clocks or prior games is used.
-/

namespace Chess.Initiative

open Mirror Rejoin

noncomputable def two (g : Game) (a x : Ply) := (g.play a).play x

structure Repair (g h : Game) (a b x y : Ply) : Prop where
  left : IsLegalPly (g.play a).current x
  right : IsLegalPly (h.play b).current y
  face : Tandem.Facing (two g a x) (two h b y)

def Fits (g h : Game) (a b : Ply) : Prop := ∃ x y, Repair g h a b x y

variable {g h : Game} {c : Color} {a b x y : Ply}

theorem Repair.flip (j : Repair g h a b x y) : Repair h g b a y x :=
  ⟨j.right,j.left,j.face.flip⟩

theorem Repair.join (j : Repair g h a b x y) (start : Tandem.Facing g h)
    (turn : g.current.turn = h.current.turn)
    (l : IsLegalPly g.current a) (r : IsLegalPly h.current b) :
    Join g.current (pos h.current) a x (mv b) (mv y) := by
  refine ⟨start.1,congrArg Color.other turn.symm,l,j.left,Mirror.legal.mpr r,?_,?_⟩
  · rw [Mirror.next]; exact Mirror.legal.mpr j.right
  change (applyPly (applyPly g.current a) x).board =
    (applyPly (applyPly (pos h.current) (mv b)) (mv y)).board
  rw [Mirror.next,Mirror.next]; exact j.face.1

theorem Repair.classify (j : Repair g h a b x y) (start : Tandem.Facing g h)
    (turn : g.current.turn = h.current.turn)
    (l : IsLegalPly g.current a) (r : IsLegalPly h.current b) :
    (x = mv b ∧ y = mv a) ∨
      (Rejoin.Exchange g.current (pos h.current) a x (mv b) (mv y) ∧
        IsCapture g.current a ∧ IsCapture h.current b ∧
        IsCapture (g.play a).current x ∧ IsCapture (h.play b).current y) := by
  have k := j.join start turn l r
  rcases k.classify with ⟨u,v⟩|exchange
  · exact .inl ⟨v.symm,by rw [u,mv_mv]⟩
  obtain ⟨m,n⟩ := exchange.left.captures l
  obtain ⟨p,q⟩ := exchange.right.captures k.other
  rw [Mirror.next] at q
  exact .inr ⟨exchange,m,Relay.reflect_capture.mp p,n,Relay.reflect_capture.mp q⟩

/-- With even one noncapturing initial move, allowing arbitrary
replies makes no difference to the existence of a join. -/
theorem literal (start : Tandem.Facing g h) (turn : g.current.turn = h.current.turn)
    (l : IsLegalPly g.current a) (r : IsLegalPly h.current b)
    (quiet : ¬IsCapture g.current a ∨ ¬IsCapture h.current b) :
    Fits g h a b ↔ Repair g h a b (mv b) (mv a) := by
  refine ⟨?_,fun w ↦ ⟨_,_,w⟩⟩
  rintro ⟨x,y,j⟩
  rcases j.classify start turn l r with ⟨rfl,rfl⟩|⟨_,p,q,_⟩
  · exact j
  exact (quiet.elim (fun no ↦ no p) (fun no ↦ no q)).elim

theorem reflected_send (c : Color) (m : Ply) : mv (send c m) = send c.other m := by
  cases c <;> simp [send,Color.other]

theorem only_swap (pair : Opposed c g h) (l : Choice c g a) (r : Choice c h b)
    (quiet : ¬IsCapture g.current (send c a) ∨ ¬IsCapture h.current (send c b)) :
    Fits g h (send c a) (send c b) ↔ swap c g h a b := by
  rw [literal pair.face (pair.left.turn.trans pair.right.turn.symm) l.1.2 r.1.2 quiet,
    reflected_send,reflected_send]
  exact ⟨fun j ↦ ⟨j.left,j.right,j.face⟩,fun j ↦ ⟨j.1,j.2.1,j.2.2⟩⟩

theorem Mover.respond (u : Mover c g) (ch : Choice c g a)
    (leg : IsLegalPly (g.play (send c a)).current x) : Mover c (two g (send c a) x) := by
  have t : (g.play (send c a)).current.turn = c.other := congrArg Color.other u.turn
  have alive := ch.2.live fun mate ↦ mate.2 ⟨_,leg⟩
  exact ⟨(u.reach.play ch.1).play ⟨alive,leg⟩,(congrArg Color.other t).trans (Color.other_other _),
    ch.2.reply (by rw [t]; exact c.other_ne) leg⟩

theorem Opposed.repair (t : Opposed c g h) (l : Choice c g a) (r : Choice c h b)
    (j : Repair g h (send c a) (send c b) x y) :
    Opposed c (two g (send c a) x) (two h (send c b) y) :=
  ⟨t.left.respond l j.left,t.right.respond r j.right,j.face⟩

end Chess.Initiative
