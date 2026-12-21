module

public import ChessPerfectPlay.Chess5154.Census

@[expose] public section

/-!
# The intervening move can be chosen from the opening replies

Every ordinary first reply other than moving the reserved pawn
or putting a knight on its transit square can be played in the
reflected game. A blocked transit square leaves no legal schedule
that insists on the double push next against *every* White move.
-/

namespace Chess.Tempo

open Exec Opening Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

theorem sheets (f : BoardIndex) : sheet f = true := by
  fin_cases f <;> decide +kernel

theorem prepare {f : BoardIndex} {a x : Ply} (ha : a ∈ white)
    (hx : x ∈ black) (apart : apartFile f x = true) :
    IsLegalPly (reflected f a) x ∧ Early f (pair a x) (applyPly (reflected f a) x) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (sheets f) a ha) x hx
  simp only [trial,apart,Bool.not_true,Bool.false_or,Bool.and_eq_true,legal_iff,play_eq] at h
  exact ⟨h.1,early_ok h.2⟩

def interrupt (f : BoardIndex) (a x : Ply) : Bool :=
  apartFile f x ||
    ([Ply.mk ⟨1,0⟩ ⟨0,2⟩ none,⟨⟨6,0⟩,⟨7,2⟩,none⟩].any fun c ↦
      legal (pair a x) c && !legal (play (pair a x) c) (push f))

theorem test_interruption (f : BoardIndex) :
    (white.all fun a ↦ black.all (interrupt f a)) = true := by
  fin_cases f <;> decide +kernel

theorem HoldsNext.apart {f : BoardIndex} {a x : Ply}
    (h : HoldsNext f (pair a x)) (ha : a ∈ white) (hx : x ∈ black) : apartFile f x = true := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (test_interruption f) a ha) x hx
  rcases Bool.or_eq_true_iff.mp ok with good | bad
  · exact good
  obtain ⟨c,_,test⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true,legal_iff,Bool.not_eq_true',play_eq] at test
  have yes := (legal_iff ..).mpr (h c test.1).1
  exact (Bool.noConfusion (yes.symm.trans test.2))

end Chess.Tempo
