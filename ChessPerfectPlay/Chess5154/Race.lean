module

public import ChessPerfectPlay.Chess5154.Stamp
public import ChessPerfectPlay.Chess5154.Reset
public import ChessPerfectPlay.Chess5154.Recall

@[expose] public section

/-!
# A continuation game with a fixed set of repetition hazards

Only the defender needs to be offered draws. A clock in [100,150)
is still playable by an attacker who inherits it at the very start.
The defender can claim even on an announced next position.
-/

namespace Chess.History

def Clear (bad : Finset ℕ) (p : Position) : Prop :=
  p.halfmoveClock < 100 ∧ stamp p ∉ bad

inductive Race (c : Color) (bad : Finset ℕ) : ℕ → Position → Prop
  | mate {n p} (turn : p.turn ≠ c) (checkmate : IsCheckmate p) : Race c bad n p
  | attack {n p m} (turn : p.turn = c) (clock : p.halfmoveClock < 150)
      (move : IsLegalPly p m) (next : Race c bad n (applyPly p m)) : Race c bad (n+1) p
  | defend {n p} (turn : p.turn ≠ c) (safe : Clear bad p)
      (moves : HasLegalPly p)
      (quiet : ∀ m, IsLegalPly p m → Clear bad (applyPly p m))
      (all : ∀ m, IsLegalPly p m → Race c bad n (applyPly p m)) : Race c bad (n+1) p

def CanWin (c : Color) (bad : Finset ℕ) (p : Position) : Prop :=
  Race c bad (Progress.budget 150 p) p

variable {c : Color} {bad small : Finset ℕ} {n k : ℕ} {p q : Position}

theorem Race.mono (h : Race c bad n p) (le : n ≤ k) : Race c bad k p := by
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

theorem Clear.lower (h : Clear bad p) (eq : SamePosition p q)
    (le : q.halfmoveClock ≤ p.halfmoveClock) : Clear bad q :=
  ⟨lt_of_le_of_lt le h.1, by rw [← stamp_eq.mpr eq]; exact h.2⟩

theorem Race.lower (h : Race c bad n p) (eq : SamePosition p q)
    (le : q.halfmoveClock ≤ p.halfmoveClock) : Race c bad n q := by
  induction h generalizing q with
  | mate ht hm => exact .mate (eq.2.1 ▸ ht) (eq.mate.mp hm)
  | attack ht hc hl _ ih =>
    exact .attack (eq.2.1.symm.trans ht) (lt_of_le_of_lt le hc) (eq.follow hl).1
      (ih (eq.follow hl).2.1 (eq.clock_mono hl le))
  | defend ht hc moves quiet _ ih =>
    obtain ⟨m, hm⟩ := moves
    refine .defend (eq.2.1 ▸ ht) (hc.lower eq le) ⟨m, (eq.follow hm).1⟩ ?_ ?_
    · intro a ha
      have src := (eq.legal a).mpr ha
      exact (quiet a src).lower (eq.follow src).2.1 (eq.clock_mono src le)
    · intro a ha
      have src := (eq.legal a).mpr ha
      exact ih a src (eq.follow src).2.1 (eq.clock_mono src le)

theorem Race.unblock (h : Race c bad n p)
    (shield : ∀ q : Position, Progress.material q.board ≤ Progress.material p.board →
      stamp q ∈ small → stamp q ∈ bad) : Race c small n p := by
  induction h with
  | mate ht hm => exact .mate ht hm
  | @attack k p m ht hc hl _ ih =>
    refine .attack ht hc hl (ih fun r hr ↦ shield r (le_trans hr ?_))
    rcases Progress.step hl with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  | @defend k p ht hc moves quiet _ ih =>
    have shrink (m) (hl : IsLegalPly p m) :
        Progress.material (applyPly p m).board ≤ Progress.material p.board := by
      rcases Progress.step hl with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    exact .defend ht ⟨hc.1,fun hb ↦ hc.2 (shield p le_rfl hb)⟩ moves
      (fun m hl ↦ ⟨(quiet m hl).1,fun hb ↦ (quiet m hl).2 (shield _ (shrink m hl) hb)⟩)
      (fun m hl ↦ ih m hl (fun r hr ↦ shield r (hr.trans (shrink m hl))))

theorem Race.not_dead (h : Race c bad n p) : ¬IsDeadPosition p := by
  induction h with
  | mate _ hm => exact fun hd ↦ hd _ .refl hm
  | @attack k p m _ _ hl _ ih =>
    exact fun hd ↦ ih (fun r path ↦ hd r (path.head ⟨m,hl,rfl⟩))
  | defend _ _ moves _ _ ih =>
    obtain ⟨m,hm⟩ := moves
    exact fun hd ↦ ih m hm (fun r path ↦ hd r (path.head ⟨m,hm,rfl⟩))

theorem CanWin.attack {m : Ply} (ht : p.turn = c) (hc : p.halfmoveClock < 150)
    (move : IsLegalPly p m) (next : CanWin c bad (applyPly p m)) : CanWin c bad p :=
  (Race.attack ht hc move next).mono (Progress.budget_lt hc move)

theorem CanWin.defend (ht : p.turn ≠ c) (hc : Clear bad p)
    (moves : HasLegalPly p) (hq : ∀ m, IsLegalPly p m → Clear bad (applyPly p m))
    (all : ∀ m, IsLegalPly p m → CanWin c bad (applyPly p m)) : CanWin c bad p := by
  have bound : p.halfmoveClock < 150 := lt_trans hc.1 (by decide)
  have pos := Progress.budget_lt bound moves.choose_spec
  have aux : Race c bad (Progress.budget 150 p - 1 + 1) p :=
    .defend ht hc moves hq (fun m hl ↦ Race.mono (all m hl)
      (Nat.le_sub_one_of_lt (Progress.budget_lt bound hl)))
  exact aux.mono (by omega)

theorem Race.bounded (h : Race c bad n p) : CanWin c bad p := by
  induction h with
  | mate ht hm => exact Race.mate ht hm
  | attack ht hc hl _ ih => exact .attack ht hc hl ih
  | defend ht hc hm hq _ ih => exact .defend ht hc hm hq ih

theorem Race.threat (h : Race c bad n p)
    (low : p.turn = c → p.halfmoveClock < 100) : Threat c p := by
  induction h with
  | mate ht hm => exact .mate ht hm
  | @attack _ p m ht hc hl _ ih =>
    exact .attack ht (low ht) hl (ih (by
      change p.turn.other = c → _
      rw [ht]; cases c <;> simp [Color.other]))
  | defend ht hc hm hq _ ih =>
    exact .defend ht hc.1 hm (fun m hl ↦ (hq m hl).1) (fun m hl ↦ ih m hl fun _ ↦ (hq m hl).1)

theorem empty_of_threat (h : Threat c p) : CanWin c ∅ p := by
  induction h with
  | mate ht hm => exact Race.mate ht hm
  | attack ht hc hl _ ih => exact .attack ht (by omega) hl ih
  | defend ht hc hm hq _ ih =>
    exact .defend ht ⟨hc,by simp⟩ hm (fun m hl ↦ ⟨hq m hl,by simp⟩) ih

end Chess.History
