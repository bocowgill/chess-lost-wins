module

public import ChessPerfectPlay.Chess5154.Line

@[expose] public section

/-!
# Exact earliest draw opportunities

A repeated knight tour makes a threefold claim available by announcement after
seven plies. If neither side claims, automatic fivefold repetition can occur
after sixteen. The continuations to mate here only certify non-deadness.
-/

namespace Chess.Line

open Exec

def move (f r g t : BoardIndex) : Ply := ⟨⟨f,r⟩,⟨g,t⟩,none⟩

def firstThree : List Ply := [move 6 0 5 2, move 6 7 5 5, move 5 2 6 0]
def backHome := move 5 5 6 7
def tour := firstThree ++ [backHome]
def seven := tour ++ firstThree
def eight := seven ++ [backHome]
def sixteen := eight ++ eight

def fools : List Ply := [move 5 1 5 2, move 4 6 4 4, move 6 1 6 3, move 3 7 7 3]

def matching (p q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.castlingRights = q.castlingRights ∧
    p.enPassantTarget = q.enPassantTarget) &&
    squares.all fun s ↦ decide (p.board s = q.board s)

theorem matching_same {p q : Position} (h : matching p q) : SamePosition p q := by
  simp [matching] at h
  exact SamePosition.of_fields (funext h.2) h.1.1 h.1.2.1 h.1.2.2

theorem tours_repeat (g : Game) (n : ℕ)
    (le : 4 * (n-1) ≤ g.previous.length)
    (eq : ∀ i : Fin n, matching (g.positions.get ⟨4*i.val, by
          have := i.isLt
          simp [Game.positions]
          omega⟩) g.current = true) : g.RepeatedAtLeast n := by
  refine ⟨fun i ↦ ⟨4*i.val,by
    have := i.isLt
    simp [Game.positions]
    omega⟩, ?_, fun i ↦ matching_same (eq i)⟩
  intro i j h
  have hv : 4*i.val = 4*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem repeated_thrice : (run .initial eight).RepeatedAtLeast 3 := by
  refine tours_repeat _ _ (by decide +kernel) ?_
  intro i
  fin_cases i <;> decide +kernel

theorem repeated_five : (run .initial sixteen).RepeatedAtLeast 5 := by
  refine tours_repeat _ _ (by decide +kernel) ?_
  intro i
  fin_cases i <;> decide +kernel

theorem first_claim :
    (∀ g : Game, Reachable g → CanClaimDraw g → 7 ≤ g.previous.length) ∧
    ∃ g : Game, Reachable g ∧ g.previous.length = 7 ∧
      ¬g.RepeatedAtLeast 3 ∧ IsLegalAction g .claimDraw := by
  constructor
  · intro g hr hc
    exact Nat.le_of_not_lt fun h ↦ hr.sequence.no_claim h hc
  · let g := run .initial seven
    have len : g.previous.length = 7 := by unfold g; rw [length]; decide
    have continuation : mateLine g (backHome :: fools) := by unfold g; decide +kernel
    have nd := mateLine.not_dead continuation
    have hg : Reachable g := reachable .initial (ms := seven) (by decide +kernel)
      (by rw [length]; decide) nd
    have hk : IsLegalPly g.current backHome :=
      (valid_cons.mp (Bool.and_eq_true_iff.mp continuation).1).1
    have live := hg.sequence.live (by omega) ⟨_,hk⟩ nd
    refine ⟨g,hg,len,fun rep ↦ ?_,live,.inl (.inr ⟨_,hk,?_⟩)⟩
    · have := hg.sequence.repeated rep
      omega
    · have rep := repeated_thrice
      rw [eight, run_append, run_cons, run_nil] at rep
      exact rep

theorem first_fivefold :
    (∀ g : Game, Reachable g → g.RepeatedAtLeast 5 → 16 ≤ g.previous.length) ∧
    ∃ g : Game, Reachable g ∧ g.previous.length = 16 ∧
      g.RepeatedAtLeast 5 ∧ AutomaticOutcome g .draw := by
  constructor
  · exact fun _ hr rep ↦ hr.sequence.repeated rep
  · let g := run .initial sixteen
    have len : g.previous.length = 16 := by unfold g; rw [length]; decide
    have continuation : mateLine g fools := by unfold g; decide +kernel
    have hr : Reachable g := reachable .initial (ms := sixteen) (by decide +kernel)
      len.le (mateLine.not_dead continuation)
    have hk : IsLegalPly g.current (move 5 1 5 2) :=
      (valid_cons.mp (Bool.and_eq_true_iff.mp continuation).1).1
    exact ⟨g,hr,len,repeated_five,.fivefoldRepetition (fun hm ↦ hm.2 ⟨_,hk⟩) repeated_five⟩

end Chess.Line
