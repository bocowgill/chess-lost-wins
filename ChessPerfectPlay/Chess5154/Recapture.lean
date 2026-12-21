module

public import ChessPerfectPlay.Chess5154.Contact

@[expose] public section

/-!
# A recapture without knowing the identity or origin of the intruder

The covering piece need not be unpinned at the outset. The post-capture king test
is part of the certificate. An attacked landing square cannot contain the moving
side's king, even if that king received support on the way in.
-/

namespace Chess.Cover

open Exec Shelter

variable {t : Mask} {c : Color} {p : Position} {m : Ply} {pc : Piece} {x y : Square}

/-- A defending piece can take on this square and leave a sufficient screen. -/
structure Answer (t : Mask) (c : Color) (y x : Square) (pc : Piece) : Prop where
  marked : t x = some (some pc)
  ours : pc.color = c
  piece : pc.kind ≠ .king
  different : x ≠ y
  promotion : ValidPromotion pc ⟨x,y,none⟩
  controls : PieceAttacks (dense t) pc x y
  screenAfter : screen (t.shift x y pc) c

theorem king_excluded (hl : IsLegalPly p m)
    (ha : IsAttackedBy (applyBoard p m) p.turn.other m.dst) :
    ∃ u, applyBoard p m m.dst = some u ∧ u.color = p.turn ∧ u.kind ≠ .king := by
  obtain ⟨⟨d,k⟩, hd, ht⟩ := landed hl.1
  refine ⟨_, hd, ht, ?_⟩
  change d = p.turn at ht
  change k ≠ .king
  rintro rfl
  exact hl.2 ⟨_, ht ▸ hd, ha⟩

private theorem capture {u : Piece}
    (hc : p.board y = some u) (ht : u.color = pc.color.other) (hk : u.kind ≠ .king)
    (h : PieceAttacks p.board pc x y) :
    PieceMovement p pc ⟨x,y,none⟩ := by
  cases eq : pc.kind <;> simp only [PieceAttacks, PieceMovement, eq] at h ⊢
  · exact .inl h.2
  · exact h.2
  · exact h.2
  · exact h.2
  · exact h
  · exact .inr (.inr (.inl ⟨h, _, hc, ht, hk⟩))

theorem replace_board (hs : p.board x = some pc) (hk : pc.kind ≠ .king)
    (hn : pc.kind ≠ .pawn ∨ p.board y ≠ none) :
    applyBoard p ⟨x,y,none⟩ =
      fun s ↦ if s = y then some pc else if s = x then none else p.board s := by
  funext s
  rcases hn with h | h <;> simp [applyBoard, hs, movedPiece, castleSide?, hk, IsEnPassant, h]

theorem recover_home {b b' : Board} (h : Home c b) (hk : pc.kind ≠ .king)
    (he : b' = fun s ↦ if s = y then some pc else if s = x then none else b s) :
    Home c b' := by
  intro s hs
  simp only [he] at hs
  split_ifs at hs
  · rw [Option.some.inj hs] at hk
    exact (hk rfl).elim
  · exact h _ hs

theorem recover_mask {b b' : Board} (h : FitsOff t b y)
    (he : b' = fun s ↦ if s = y then some pc else if s = x then none else b s) :
    Fits (t.shift x y pc) b' := by
  intro s v hv
  simp only [he]
  unfold Mask.shift at hv
  split_ifs at hv ⊢ <;> first | exact Option.some.inj hv | exact h s (by assumption) v hv

theorem Answer.reply (cert : Answer t p.turn.other m.dst x pc)
    (fit : FitsOff t (applyBoard p m) m.dst) (home : Home p.turn.other p.board)
    (clear : Clear p.turn.other p.board) (hl : IsLegalPly p m) :
    IsLegalPly (applyPly p m) ⟨x,m.dst,none⟩ := by
  have hs := fit _ cert.different _ cert.marked
  have hc := attack_dense fit cert.controls
  obtain ⟨u, hu, he, hk⟩ := king_excluded hl ⟨_, _, hs, cert.ours, hc⟩
  have eq : u.color = p.turn.other.other := by rw [Color.other_other]; exact he
  have he' : (applyPly p m).board m.dst ≠ none := by
    change applyBoard p m m.dst ≠ none
    rw [hu]
    simp
  have upd := replace_board (p := applyPly p m) (y := m.dst) hs cert.piece (.inr he')
  constructor
  · refine ⟨_, hs, cert.ours, cert.different, ?_, cert.promotion, capture hu ?_ hk hc⟩
    · have eu : (applyPly p m).board m.dst = some u := hu
      simp only [DestinationAllowed, eu]
      exact ⟨eq,hk⟩
    · rw [cert.ours]
      exact eq
  · refine safe (recover_mask fit upd) cert.screenAfter
      (recover_home (home.after hl.1 (Ne.symm (apart _))) cert.piece upd) ?_
    intro s hj heq
    simp only [upd] at heq
    split_ifs at heq
    · have bad := congrArg Piece.color (Option.some.inj heq)
      exact apart p.turn.other (bad.symm.trans cert.ours)
    · exact clear s hj (outside hl.1 (by assumption) (by decide) heq)

end Chess.Cover
