module

public import ChessPerfectPlay.Chess5154.Moves
public import ChessPerfectPlay.Chess5154.Table

@[expose] public section

/-!
# Bounded mating trees and the exact finite decision problem

The bound counts plies. Running out of plies fails to prove a win. Only the
proved full bound (or some separate proof of coverage) licenses a no-win conclusion.
-/

namespace Chess

/-- A reduced mating tree of height at most `n`. A terminal mate costs zero plies. -/
inductive Within (c : Color) : ℕ → Position → Prop
  | mate {n p} (turn : p.turn ≠ c) (checkmate : IsCheckmate p) : Within c n p
  | attack {n p m} (turn : p.turn = c) (clock : p.halfmoveClock < 100)
      (move : IsLegalPly p m) (next : Within c n (applyPly p m)) : Within c (n+1) p
  | defend {n p} (turn : p.turn ≠ c) (clock : p.halfmoveClock < 100)
      (moves : HasLegalPly p)
      (quiet : ∀ m, IsLegalPly p m → (applyPly p m).halfmoveClock < 100)
      (all : ∀ m, IsLegalPly p m → Within c n (applyPly p m)) : Within c (n+1) p

namespace Within

variable {c : Color} {n k : ℕ} {p q : Position}

theorem threat (h : Within c n p) : Threat c p := by
  induction h with
  | mate ht hm => exact .mate ht hm
  | attack ht hc hl _ ih => exact .attack ht hc hl ih
  | defend ht hc hm hq _ ih => exact .defend ht hc hm hq ih

theorem mono (h : Within c n p) (le : n ≤ k) : Within c k p := by
  induction h generalizing k with
  | mate ht hm => exact .mate ht hm
  | attack ht hc hl _ ih =>
    cases k with
    | zero => omega
    | succ j => exact .attack ht hc hl (ih (Nat.le_of_succ_le_succ le))
  | defend ht hc hm hq _ ih =>
    cases k with
    | zero => omega
    | succ j => exact .defend ht hc hm hq (fun m hl ↦ ih m hl (Nat.le_of_succ_le_succ le))

theorem lower (h : Within c n p) (eq : SamePosition p q)
    (le : q.halfmoveClock ≤ p.halfmoveClock) : Within c n q := by
  induction h generalizing q with
  | mate ht hm => exact .mate (eq.2.1 ▸ ht) (eq.mate.mp hm)
  | attack ht hc hl _ ih =>
    exact .attack (eq.2.1.symm.trans ht) (lt_of_le_of_lt le hc) (eq.follow hl).1
      (ih (eq.follow hl).2.1 (eq.clock_mono hl le))
  | defend ht hc moves quiet _ ih =>
    obtain ⟨m, hm⟩ := moves
    refine .defend (eq.2.1 ▸ ht) (lt_of_le_of_lt le hc) ⟨m, (eq.follow hm).1⟩ ?_ ?_
    · intro a ha
      have src := (eq.legal a).mpr ha
      exact lt_of_le_of_lt (eq.clock_mono src le) (quiet a src)
    · intro a ha
      have src := (eq.legal a).mpr ha
      exact ih a src (eq.follow src).2.1 (eq.clock_mono src le)

theorem zero_iff : Within c 0 p ↔ p.turn ≠ c ∧ IsCheckmate p := by
  constructor
  · rintro ⟨ht, hm⟩
    exact ⟨ht, hm⟩
  · exact fun h ↦ .mate h.1 h.2

theorem attack_iff (ht : p.turn = c) :
    Within c (n+1) p ↔ p.halfmoveClock < 100 ∧
      ∃ m, IsLegalPly p m ∧ Within c n (applyPly p m) := by
  constructor
  · intro h
    cases h with
    | mate | defend => contradiction
    | attack _ hc hl next => exact ⟨hc, _, hl, next⟩
  · rintro ⟨hc, m, hm, hw⟩
    exact .attack ht hc hm hw

theorem defend_iff (ht : p.turn ≠ c) :
    Within c (n+1) p ↔ IsCheckmate p ∨
      (p.halfmoveClock < 100 ∧ HasLegalPly p ∧
        ∀ m, IsLegalPly p m →
          (applyPly p m).halfmoveClock < 100 ∧ Within c n (applyPly p m)) := by
  constructor
  · intro h
    cases h with
    | attack => contradiction
    | mate _ hm => exact .inl hm
    | defend _ hc hm hq all => exact .inr ⟨hc, hm, fun m hl ↦ ⟨hq m hl, all m hl⟩⟩
  · rintro (hm | ⟨hc, hm, hall⟩)
    · exact .mate ht hm
    · exact .defend ht hc hm (fun m hl ↦ (hall m hl).1) (fun m hl ↦ (hall m hl).2)

end Within

theorem Threat.bounded {c : Color} {p : Position} (h : Threat c p) :
    Within c (Progress.budget 100 p) p := by
  induction h with
  | mate ht hm => exact .mate ht hm
  | attack ht hc move _ ih =>
    exact (Within.attack ht hc move ih).mono (Progress.budget_lt hc move)
  | @defend p ht hc moves hq _ ih =>
    have pos := Progress.budget_lt hc moves.choose_spec
    have aux : Within c (Progress.budget 100 p - 1 + 1) p :=
      .defend ht hc moves hq (fun m hl ↦ (ih m hl).mono
        (Nat.le_sub_one_of_lt (Progress.budget_lt hc hl)))
    exact aux.mono (by omega)

/-- No attack ever needs more than this conservative number of plies from the start. -/
theorem initial_threat (c : Color) : Threat c initialPosition ↔ Within c 12700 initialPosition := by
  refine ⟨fun h ↦ ?_, Within.threat⟩
  have hb := h.bounded
  rw [Progress.initial_budget] at hb
  exact hb

namespace Exec

/-- Depth-limited AND/OR search, including current and prospective 50-move claims. -/
def search (c : Color) : ℕ → Position → Bool
  | 0, p => decide (p.turn ≠ c) && mate p
  | n+1, p =>
    if p.turn = c then
      decide (p.halfmoveClock < 100) && (moves p).any fun m ↦ search c n (play p m)
    else
      mate p || (decide (p.halfmoveClock < 100) && !(moves p).isEmpty &&
        (moves p).all fun m ↦
          let q := play p m
          decide (q.halfmoveClock < 100) && search c n q)

theorem search_iff (c : Color) (n : ℕ) (p : Position) :
    search c n p = true ↔ Within c n p := by
  induction n generalizing p with
  | zero => simp [search, Within.zero_iff]
  | succ n ih =>
    by_cases ht : p.turn = c
    · simp [search, ht, Within.attack_iff ht, ih]
    · simp [search, ht, Within.defend_iff ht, ih, ← Bool.not_eq_true, empty_iff, and_assoc]

/-- This expression has a mathematical specification, but its full evaluation
could require an enormous computation. Proof of equivalence does not evaluate it. -/
def drawTest : Bool :=
  !(search .white 12700 initialPosition) && !(search .black 12700 initialPosition)

theorem drawTest_iff : drawTest = true ↔ WhiteCanAvoidLoss ∧ BlackCanAvoidLoss := by
  rw [draw_iff_no_threat, initial_threat, initial_threat]
  simp [drawTest, ← Bool.not_eq_true, search_iff, and_comm]

end Exec
end Chess
