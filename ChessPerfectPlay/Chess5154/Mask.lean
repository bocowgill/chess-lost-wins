module

public import ChessPerfectPlay.Chess5154.Shelter

@[expose] public section

/-!
# Partial board specifications for defending a stationary king

The outer option records whether the specification says anything about the square.
A known vacancy is different from an unconstrained square. Safety must hold for every
completion, including hostile pieces appearing at any of the unconstrained squares.
Knight checks are handled by a separate condition on just four squares.
-/

namespace Chess.Cover

open Exec Shelter

abbrev Mask := Square → Option (Option Piece)

def Fits (t : Mask) (b : Board) : Prop := ∀ s v, t s = some v → b s = v

def Home (c : Color) (b : Board) : Prop := ∀ s, b s = some ⟨c, .king⟩ → s = kingHome c

def Clear (c : Color) (b : Board) : Prop :=
  ∀ s ∈ jumps c, b s ≠ some ⟨c.other, .knight⟩

def aligned (x y : Square) : Prop :=
  x ≠ y ∧ (x.file = y.file ∨ x.rank = y.rank ∨ fileDistance x y = rankDistance x y)

def adjacent (x y : Square) : Prop :=
  x ≠ y ∧ fileDistance x y ≤ 1 ∧ rankDistance x y ≤ 1

instance (x y : Square) : Decidable (aligned x y) := by unfold aligned; infer_instance
instance (x y : Square) : Decidable (adjacent x y) := by unfold adjacent; infer_instance
instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment StrictlyBetween
  infer_instance

def secure (t : Mask) (c : Color) (x : Square) : Bool :=
  match t x with
  | some none => true
  | some (some pc) => decide (pc.color = c)
  | none =>
    let y := kingHome c
    !decide (adjacent x y) &&
      (!decide (aligned x y) ||
        squares.any fun z ↦ (t z).join.isSome && decide (OnOpenSegment x y z))

def screen (t : Mask) (c : Color) := squares.all (secure t c)

def knightTest (c : Color) (s : Square) : Bool :=
  decide ((fileDistance s (kingHome c) = 1 ∧ rankDistance s (kingHome c) = 2 ∨
           fileDistance s (kingHome c) = 2 ∧ rankDistance s (kingHome c) = 1) →
    s ∈ jumps c)

private theorem knightProof (c : Color) : (squares.all (knightTest c)) = true := by
  cases c <;> decide +kernel

variable {t : Mask} {b : Board} {c : Color}

theorem safe (fit : Fits t b) (screened : screen t c) (home : Home c b) (clear : Clear c b) :
    ¬InCheck b c := by
  rintro ⟨k, hk, x, ⟨d, a⟩, hx, he, ha⟩
  change d = c.other at he
  subst d
  rw [home _ hk] at ha
  have noKnight : a ≠ .knight := by
    rintro rfl
    have check := of_decide_eq_true (show knightTest c x from
      List.all_eq_true.mp (knightProof c) x (mem_squares _))
    exact clear x (check ha) hx
  have hs := List.all_eq_true.mp screened x (mem_squares _)
  unfold secure at hs
  cases h : t x with
  | some pc =>
    have eq := (fit x _ h).symm.trans hx
    rw [h, eq] at hs
    exact (show c.other ≠ c by cases c <;> decide) (of_decide_eq_true hs)
  | none =>
    simp only [h, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hs
    have ray : aligned x (kingHome c) → PathClear b x (kingHome c) → False := by
      intro hr hp
      obtain ⟨s, _, hv, hb⟩ := hs.2.resolve_left (not_not.mpr hr)
      cases hm : t s with
      | none => simp [hm] at hv
      | some v =>
        have eq := (fit s _ hm).symm.trans (hp s hb)
        simp [hm, eq] at hv
    cases a with
    | pawn =>
      obtain ⟨hf, hd⟩ := (show PawnAttacks c.other x (kingHome c) from ha)
      apply hs.1
      refine ⟨?_, hf.le, ?_⟩
      · rintro rfl
        simp [fileDistance] at hf
      · unfold rankDistance Nat.dist
        cases c <;> simp only [Color.other] at hd <;> omega
    | king => exact hs.1 ha
    | knight => contradiction
    | queen => exact ray ⟨ha.1, ha.2.1⟩ ha.2.2
    | bishop => exact ray ⟨ha.1, .inr (.inr ha.2.1)⟩ ha.2.2
    | rook => exact ray ⟨ha.1, ha.2.1.imp_right Or.inl⟩ ha.2.2

/-- A verified screen need not describe any of the enemy's non-knight pieces. -/
def Mask.shift (t : Mask) (x y : Square) (pc : Piece) : Mask := fun s ↦
  if s = y then some (some pc) else if s = x then some none else t s

end Chess.Cover
