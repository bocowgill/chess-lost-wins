module

public import ChessPerfectPlay.Chess5154.OpeningCycle
public import ChessPerfectPlay.Chess5154.Shadow

@[expose] public section

/-!
# Trading a knight's two moves for the initiative

After any first knight move and any legal reply the knight can go
back. Mirror the remaining board. It differs from an ordinary
one-ply opening by the turn, the clock and possibly a raw en
passant field. No history gets to pass or ignore a draw claim.
-/

namespace Chess.Initiative

open Mirror Tempo Tempo.Grid Opening Exec

def undo (i : Jump) : Ply := ⟨(act (K i)).dst,(act (K i)).src,none⟩
def firstBoard (a : Move) : Position := play initialPosition (act a)
def returned (i : Jump) (a : Move) := play (pair (act (K i)) (reply a)) (undo i)

/-- Change the side, clear the en passant field, and specify the clock. -/
def toMove (p : Position) (c : Color) (n : ℕ) : Position :=
  { p with turn := c, enPassantTarget := none, halfmoveClock := n }

def added : Move → ℕ
  | .inl _ => 1
  | .inr _ => 2

def ahead (a : Move) :=
  toMove (firstBoard a) .white ((firstBoard a).halfmoveClock + added a)

def probe (i : Jump) (a : Move) : Bool :=
  legal (pair (act (K i)) (reply a)) (undo i) &&
    sameDry (pos (returned i a)) (ahead a) &&
    dry (firstBoard a) && decide ((pos (returned i a)).enPassantTarget = none)

set_option maxHeartbeats 8000000 in
theorem tests : ∀ i a, probe i a = true := by decide +kernel

variable {a : Move} {i : Jump}

theorem return_legal (i : Jump) (a : Move) :
    IsLegalPly (pair (act (K i)) (reply a)) (undo i) :=
  (legal_iff _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (tests i a)).1).1).1

theorem compared (i : Jump) (a : Move) : pos (returned i a) = ahead a := by
  have ok := tests i a
  simp only [probe,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq := sameDry_sound ok.1.1.2
  have ext (p q : Position) (h : SamePosition p q) (t : p.enPassantTarget = q.enPassantTarget)
      (k : p.halfmoveClock = q.halfmoveClock) : p = q := by
    obtain ⟨b,d,r,_⟩ := h
    have := funext b
    cases p; cases q; simp_all
  exact ext _ _ eq.1 ok.2 eq.2

theorem untouched (a : Move) : SamePosition (firstBoard a)
    (toMove (firstBoard a) .black 0) := by
  have ok := tests 0 a
  simp only [probe,Bool.and_eq_true] at ok
  refine ⟨fun _ ↦ rfl, by simp [firstBoard,toMove,play_eq,applyPly,initialPosition,Color.other],
    rfl,fun m ↦ ⟨fun hit ↦ (dry_no ok.1.2 m hit).elim,?_⟩⟩
  rintro ⟨_,v,_,take⟩
  cases take.2.2.1

/-- Every individual losing cell in a knight row has this implication,
without assuming anything about the root. -/
theorem free_turn (h : Value .black (K i) a) : Threat .white (ahead a) := by
  rw [←compared i a]
  have playOn := return_legal i a
  have result : Threat .black (returned i a) := by
    unfold Value at h
    rw [returned,play_eq]
    cases h with
    | mate _ mat => exact (mat.2 ⟨_,playOn⟩).elim
    | attack bad =>
      change Color.white = .black at bad
      cases bad
    | defend _ _ _ _ all => exact all _ playOn
  exact reverse result

def InitiativeAt (a : Move) : Prop :=
  Threat .black (firstBoard a) ∧ Threat .white (ahead a)

theorem from_black (win : Wins .black) (a : Move) : Threat .black (firstBoard a) := by
  have w := (Threat.wins_iff _).mp win
  have leg := (first_iff _).mpr (row a)
  rw [firstBoard,play_eq]
  cases w with
  | mate _ mm => exact (mm.2 ⟨_,leg⟩).elim
  | attack bad => cases bad
  | defend _ _ _ _ all => exact all _ leg

theorem necessary (win : Wins .black) (i : Jump) :
    ∃ a, Value .black (K i) a ∧ InitiativeAt a := by
  obtain ⟨a,h⟩ := black_wins.mp win (K i)
  exact ⟨a,h,from_black win a,free_turn h⟩

theorem both_at_zero (h : InitiativeAt a) (c : Color) :
    Threat c (toMove (firstBoard a) c 0) := by
  cases c with
  | white =>
    exact h.2.lower (SamePosition.of_fields rfl rfl rfl rfl) (Nat.zero_le _)
  | black => exact h.1.lower (untouched a) (Nat.zero_le _)

end Chess.Initiative
