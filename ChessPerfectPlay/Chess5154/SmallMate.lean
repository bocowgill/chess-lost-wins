module

public import ChessPerfectPlay.Chess5154.SmallMoves

@[expose] public section

/-!
# A tactical exit shared by smaller rectangles and full chess

The integer bound counts moves of the attacking side. A side
without moves must be checkmated, not just out of moves. For the
frozen orthodox game a time hypothesis and, separately, a history
argument are required to turn this local tree into a forced result.
-/

namespace Chess.Small

inductive MateBy (r : Rules) (c : Color) : ℕ → Position → Prop
  | mate {n p} (turn : p.turn ≠ c) (hit : Mated r p) : MateBy r c n p
  | strike {n p m} (turn : p.turn = c) (ok : r.legal p m) (next : MateBy r c n (applyPly p m)) :
      MateBy r c (n+1) p
  | resist {n p} (turn : p.turn ≠ c) (act : HasMove r p)
      (all : ∀ m, r.legal p m → MateBy r c n (applyPly p m)) : MateBy r c n p

namespace MateBy

variable {r : Rules} {c : Color} {p q : Position} {n k : ℕ} {m : Ply}

theorem longer (h : MateBy r c n p) (le : n ≤ k) : MateBy r c k p := by
  induction h generalizing k with
  | mate t hit => exact .mate t hit
  | strike t ok _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .strike t ok (ih (by omega))
  | resist t act _ ih => exact .resist t act fun m ok ↦ ih m ok le

theorem reply (h : MateBy r c n p) (t : p.turn ≠ c) (ok : r.legal p m) :
    MateBy r c n (applyPly p m) := by
  cases h with
  | mate _ hit => exact (hit.2 ⟨m,ok⟩).elim
  | strike own => exact (t own).elim
  | resist _ _ all => exact all m ok

theorem lock (r : Rules) (c : Color) : Lock r c (fun s ↦ ∃ t, MateBy r c t s) := by
  constructor
  · rintro s ⟨t,h⟩ own lose
    cases h with
    | strike _ ok => exact lose.2 ⟨_,ok⟩
    | mate k | resist k => exact k own
  · rintro s ⟨t,h⟩ own _
    cases h with
    | strike _ ok next => exact ⟨_,ok,_,next⟩
    | mate k | resist k => exact (k own).elim
  · rintro s m ⟨t,h⟩ other ok
    exact ⟨t,h.reply other ok⟩

theorem holds (h : MateBy r c n p) : Holds r c p := (lock r c).holds ⟨n,h⟩

theorem defeats (h : MateBy r c n p) : ¬Holds r c.other p := by
  rintro ⟨f,policy,safe⟩
  induction h with
  | mate t hit => exact safe _ .refl (Color.other_of_ne (Ne.symm t)).symm hit
  | strike own ok _ ih =>
    apply ih
    intro q path
    exact safe q (path.head ⟨_,ok,fun eq ↦ by
      have bad := own.symm.trans eq
      cases c <;> contradiction,rfl⟩)
  | @resist n p turn moves _ ih =>
    have t := (Color.other_of_ne (Ne.symm turn)).symm
    have ok := policy p t moves
    exact ih _ ok fun q path ↦ safe q (path.head ⟨_,ok,fun _ ↦ rfl,rfl⟩)

theorem orthodox_threat (h : MateBy orthodox c n p)
    (clock : p.halfmoveClock + 2*n < 100 + if p.turn = c then 1 else 0) : Threat c p := by
  induction h with
  | mate turn hit => exact .mate turn hit
  | @strike n p m own ok _ ih =>
    have leg : IsLegalPly p m := ok
    rw [ite_eq_left own] at clock
    refine .attack own (by omega) leg (ih ?_)
    rcases Progress.step leg with u|u <;> omega
  | @resist n p other moves all ih =>
    rw [ite_eq_right other] at clock
    have plus (m) (ok : IsLegalPly p m) :
        (applyPly p m).halfmoveClock + 2*n < 101 := by
      rcases Progress.step ok with u|u <;> omega
    refine .defend other (by omega) moves ?_ ?_
    · intro m ok
      cases n with
      | zero =>
        have turn : (applyPly p m).turn = c := Color.other_of_ne other
        have next := all m ok
        cases next with
        | mate bad | resist bad => exact (bad turn).elim
      | succ => have := plus m ok; omega
    intro m ok
    have t : (applyPly p m).turn = c := Color.other_of_ne other
    apply ih m ok
    rw [ite_eq_left t]
    exact plus m ok

end MateBy
end Chess.Small
