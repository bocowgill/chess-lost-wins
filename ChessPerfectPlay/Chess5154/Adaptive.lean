module

public import ChessPerfectPlay.Chess5154.Universal

@[expose] public section

/-!
# One schedule for both defenses

The same file can be advanced at once, or on Black's second turn.
Both that choice and the intervening move may depend on White's
opening. White can then start with one step on this file against
every opponent. En-passant rights need not match.
-/

namespace Chess.Tempo

open Exec Opening Mirror

def PlanFor (f : BoardIndex) (a : Ply) : Prop :=
  ¬Threat .white (direct f a) ∨ ∃ x ∈ black, HoldsNext f (pair a x)

/-- All unrestricted continuations, from one plan per White move. -/
def Schedule (f : BoardIndex) : Prop := ∀ a ∈ white, PlanFor f a

variable {f : BoardIndex} {a x : Ply}

theorem HoldsFile.schedule (h : HoldsFile f) : Schedule f :=
  fun a ha ↦ .inl (h a ha)

theorem PlanFor.asBlack (h : PlanFor f a) : ∃ b ∈ black, ¬Threat .white (pair a b) := by
  rcases h with safe | ⟨b,hb,wait⟩
  · exact ⟨push f,push_mem f,safe⟩
  exact ⟨b,hb,wait.safe rfl⟩

theorem HoldsNext.asWhite (h : HoldsNext f (pair a x)) (ha : a ∈ white) (hx : x ∈ black) :
    ¬Threat .black (pair (one f) (mv a)) := by
  intro bad
  obtain ⟨leg,early⟩ := prepare ha hx (h.apart ha hx)
  have win : Threat .white (reflected f a) := Mirror.reverse bad
  cases win with
  | attack ht => contradiction
  | mate _ hm => exact hm.2 ⟨_,leg⟩
  | defend _ _ _ _ all => exact early.carry h (all _ leg)

theorem PlanFor.asWhite (h : PlanFor f a) (ha : a ∈ white) :
    ¬Threat .black (pair (one f) (mv a)) := by
  rcases h with safe | ⟨b,hb,wait⟩
  · exact fun attack ↦ safe (reverse_win f ha attack)
  exact wait.asWhite ha hb

/-- The white opening is the short push. The player can vary how to
continue after observing Black's first reply. -/
theorem Schedule.solve (h : Schedule f) : WhiteCanAvoidLoss ∧ BlackCanAvoidLoss := by
  rw [draw_iff]
  refine ⟨⟨one f,one_mem f,?_⟩,fun a ha ↦ (h _ ha).asBlack⟩
  intro b hb
  simpa only [mv_mv] using (h _ (back hb)).asWhite (back hb)

/-- If either player wins, every candidate file has a row attacking
both the immediate push and every legally schedulable delayed push.
For a blocked schedule the obstruction can simply be illegality. -/
theorem counterSchedule (win : Wins .white ∨ Wins .black) (file : BoardIndex) :
    ∃ m ∈ white, Threat .white (direct file m) ∧ ∀ b ∈ black, ∃ c,
      IsLegalPly (pair m b) c ∧
      (IsLegalPly (applyPly (pair m b) c) (push file) →
        Threat .white (applyPly (applyPly (pair m b) c) (push file))) := by
  have fail : ¬Schedule file := by
    intro h
    obtain ⟨hw,hb⟩ := h.solve
    rcases win with w | b
    · exact w.excludes (black_avoids.mp hb)
    exact b.excludes (white_avoids.mp hw)
  unfold Schedule PlanFor HoldsNext at fail
  push Not at fail
  exact fail

end Chess.Tempo
