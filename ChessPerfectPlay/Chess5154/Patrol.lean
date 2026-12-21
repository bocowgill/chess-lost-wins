module

public import ChessPerfectPlay.Chess5154.Watch

@[expose] public section

/-!
# Complete play up to the first unresolved contact

One transition covers every move with an unobserved landing. Landing on
a watched square can be handled by a certified recapture or left as a
specified exit. Only captures of marked pieces may be exits.
-/

namespace Chess.Cover

structure Patrol (d : Color) (S : Type) where
  mask : S → Mask
  exit : S → Square → Prop
  secure : ∀ i, Secure d (mask i)
  idle : ∀ i, ∃ j x y pc, Transfer d (mask i) (mask j) x y pc ∧
    mask i y = some none ∧ pc.kind ≠ .pawn
  meet : ∀ i y, (mask i y).isSome = true → ¬exit i y →
    ∃ j x pc, Transfer d (mask i) (mask j) x y pc
  marked : ∀ i y, exit i y → ∃ pc, mask i y = some (some pc)

namespace Patrol

variable {d : Color} {S : Type} (F : Patrol d S) {i : S} {p : Position} {m : Ply}

def OnDuty (p : Position) : Prop := ∃ i, ReadyAt d (F.mask i) p

def CanStart (p : Position) : Prop :=
  ∃ m, IsLegalPly p m ∧ F.OnDuty (applyPly p m)

/-- There is a legal response to *every* opposing action other than a
named exit. For a claim, non-loss is immediate without a reply. -/
theorem respond (turn : p.turn = d.other) (h : ReadyAt d (F.mask i) p)
    (hl : IsLegalPly p m) (ordinary : ¬F.exit i m.dst) :
    F.CanStart (applyPly p m) := by
  have ht := turn.trans_ne (apart _)
  have next : (applyPly p m).turn = d := by change p.turn.other = d; rw [turn,Color.other_other]
  have fit := h.fit.after (F.secure i).localPieces ht h.ep hl.1
  by_cases watch : (F.mask i m.dst).isSome = true
  · obtain ⟨j,x,pc,z⟩ := F.meet _ _ watch ordinary
    have eq : p.turn.other = d := next
    obtain ⟨leg,ready⟩ := Transfer.take (p := p) (m := m)
      (show Transfer p.turn.other (F.mask i) (F.mask j) x m.dst pc by rw [eq]; exact z)
      (by rw [eq]; exact F.secure j) hl (by rw [eq]; exact h.home) fit
    rw [eq] at ready
    exact ⟨_,leg,j,ready⟩
  · have skip : F.mask i m.dst = none := by simpa using watch
    have all : Fits (F.mask i) (applyPly p m).board := fit.full skip
    obtain ⟨j,x,y,pc,z,vacant,free⟩ := F.idle i
    obtain ⟨leg,ready⟩ := Transfer.wait (p := applyPly p m)
      (show Transfer (applyPly p m).turn (F.mask i) (F.mask j) x y pc by rw [next]; exact z)
      (by rw [next]; exact F.secure j)
      (by rw [next]; exact h.home.after hl.1 ht) all vacant free
    rw [next] at ready
    exact ⟨_,leg,j,ready⟩

theorem hit (h : ReadyAt d (F.mask i) p)
    (hl : IsLegalPly p m) (gate : F.exit i m.dst) :
    (∃ k, k ≠ .king ∧ p.board m.dst = some ⟨d,k⟩) ∧
      (applyPly p m).halfmoveClock = 0 ∧
      Progress.material (applyPly p m).board < Progress.material p.board := by
  obtain ⟨⟨c,k⟩, marked⟩ := F.marked _ _ gate
  have eq : c = d := (F.secure i).localPieces.ours _ _ marked
  subst c
  have target := h.fit _ _ marked
  obtain ⟨_,_,_,_,ok,_⟩ := hl.1
  unfold DestinationAllowed at ok
  rw [target] at ok
  have reset := clock_zero (p := p) (m := m) (.inr (.inl (by rw [target]; simp)))
  refine ⟨⟨_,ok.2,target⟩,reset,?_⟩
  rcases Progress.step hl with h | h
  · exact h.1
  · have := h.2
    omega

end Patrol

end Chess.Cover
