module

public import ChessPerfectPlay.Chess5154.Key

@[expose] public section

/-!
# A mating test without histories

A threat is a tree of legal moves ending in mate against every defense. The defender
can stop a line at 100 quiet plies, including by announcing a legal move. There is no
repetition test, dead-position test, previous-position list, or 150-ply test in this tree.
The equivalence to the full game at the initial position is proved in Reduction.
-/

namespace Chess

/-- A forcing tree for `c` in the smaller game. The opponent case requires a move
to avoid accepting stalemate. The bound on *each* reply handles prospective claims. -/
inductive Threat (c : Color) : Position → Prop
  | mate {p} (turn : p.turn ≠ c) (checkmate : IsCheckmate p) : Threat c p
  | attack {p m} (turn : p.turn = c) (clock : p.halfmoveClock < 100)
      (move : IsLegalPly p m) (next : Threat c (applyPly p m)) : Threat c p
  | defend {p} (turn : p.turn ≠ c) (clock : p.halfmoveClock < 100)
      (moves : HasLegalPly p)
      (quiet : ∀ m, IsLegalPly p m → (applyPly p m).halfmoveClock < 100)
      (all : ∀ m, IsLegalPly p m → Threat c (applyPly p m)) : Threat c p

namespace Threat

variable {c : Color} {p q : Position}

theorem lower (h : Threat c p) (eq : SamePosition p q)
    (le : q.halfmoveClock ≤ p.halfmoveClock) : Threat c q := by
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
    intro a ha
    have src := (eq.legal a).mpr ha
    have mono := eq.clock_mono src le
    exact ih a src (eq.follow src).2.1 mono

theorem hasMate (h : Threat c p) :
    ∃ q, Relation.ReflTransGen Position.Next p q ∧ IsCheckmate q ∧ q.turn ≠ c := by
  induction h with
  | mate ht hm => exact ⟨_, .refl, hm, ht⟩
  | @attack p m _ _ hl _ ih =>
    obtain ⟨q, hq, ht⟩ := ih
    exact ⟨q, hq.head ⟨m, hl, rfl⟩, ht⟩
  | defend _ _ moves _ _ ih =>
    obtain ⟨m, hm⟩ := moves
    obtain ⟨q, hq, ht⟩ := ih m hm
    exact ⟨q, hq.head ⟨m, hm, rfl⟩, ht⟩

theorem not_dead (h : Threat c p) : ¬IsDeadPosition p := by
  obtain ⟨q, path, mate, _⟩ := h.hasMate
  exact fun hd ↦ hd q path mate

theorem turn_of_mate (h : Threat c p) (hm : IsCheckmate p) : p.turn.other = c := by
  cases h with
  | mate ht => exact Color.other_of_ne ht
  | attack _ _ hl => exact (hm.2 ⟨_, hl⟩).elim
  | defend _ _ hmoves => exact (hm.2 hmoves).elim

theorem not_stale (h : Threat c p) (hs : IsStalemate p) : False := by
  cases h with
  | mate _ hm => exact hs.1 hm.1
  | attack _ _ hl => exact hs.2 ⟨_, hl⟩
  | defend _ _ hmoves => exact hs.2 hmoves

theorem clock (h : Threat c p) (hm : ¬IsCheckmate p) : p.halfmoveClock < 100 := by
  cases h with
  | mate _ hmate => contradiction
  | attack _ hc | defend _ hc => exact hc

/-- The first clock at which the attack fails (101 for a checkmate). Zero means
the attack fails even on a fresh clock. The table is constant on repetition keys. -/
noncomputable def cut (c : Color) (p : Position) : ℕ :=
  open Classical in
    Nat.findGreatest (fun n ↦ n = 0 ∨ Threat c (p.atClock (n - 1))) 101

theorem cut_le (c : Color) (p : Position) : cut c p ≤ 101 := by
  classical
  exact Nat.findGreatest_le _

theorem atCut (c : Color) (p : Position) :
    cut c p = 0 ∨ Threat c (p.atClock (cut c p - 1)) := by
  classical
  exact Nat.findGreatest_spec (P := fun n ↦ n = 0 ∨ Threat c (p.atClock (n - 1)))
    (Nat.zero_le 101) (.inl rfl)

theorem lt_cut (h : Threat c p) (hc : p.halfmoveClock ≤ 100) :
    p.halfmoveClock < cut c p := by
  classical
  exact Nat.le_findGreatest (P := fun n ↦ n = 0 ∨ Threat c (p.atClock (n - 1)))
    (Nat.succ_le_succ hc) (.inr h)

theorem of_lt_cut (h : p.halfmoveClock < cut c p) : Threat c p := by
  rcases atCut c p with hz | hw
  · omega
  · apply hw.lower (SamePosition.atClock _ _)
    change p.halfmoveClock ≤ cut c p - 1
    omega

theorem cut_iff (c : Color) {p : Position} (hc : p.halfmoveClock ≤ 100) :
    Threat c p ↔ p.halfmoveClock < cut c p := ⟨fun h ↦ h.lt_cut hc, of_lt_cut⟩

theorem cut_same (c : Color) (eq : SamePosition p q) : cut c p = cut c q := by
  have aux {a b : Position} (h : SamePosition a b) : cut c a ≤ cut c b := by
    rcases atCut c a with hz | hw
    · exact hz ▸ Nat.zero_le _
    · have e := ((SamePosition.atClock a (cut c a - 1)).trans h).trans
        (SamePosition.atClock b (cut c a - 1)).symm
      have hb := hw.lower e le_rfl
      have ht := cut_le c a
      classical
      exact Nat.le_findGreatest (P := fun n ↦ n = 0 ∨ Threat c (b.atClock (n - 1)))
        ht (.inr hb)
  exact le_antisymm (aux eq) (aux eq.symm)

/-- Rank of a repetition key for a particular attacker. Higher tolerance for quiet
moves improves the rank within the same material class. -/
noncomputable def rank (c : Color) (p : Position) : ℕ :=
  101 * Progress.material p.board + (101 - cut c p)

theorem rank_same (c : Color) (eq : SamePosition p q) : rank c p = rank c q := by
  rw [rank, rank, eq.board, cut_same c eq]

/-- Traverse an edge chosen at the *latest* winning clock. The real game may
have a smaller clock. A quiet edge improves the cut, and a reset lowers material. -/
theorem rank_step {m : Ply} (hl : IsLegalPly (p.atClock (cut c p - 1)) m)
    (hc : cut c p - 1 < 100) (ht : Threat c (applyPly (p.atClock (cut c p - 1)) m)) :
    rank c (applyPly p m) < rank c p := by
  have k := cut_le c p
  have e := ((SamePosition.atClock p _).follow hl).2.1
  rw [← rank_same c e]
  unfold rank
  rcases Progress.step hl with ⟨lt, hz⟩ | ⟨le, hs⟩
  · change Progress.material _ < Progress.material p.board at lt
    have pos := ht.lt_cut (by omega)
    omega
  · change Progress.material _ ≤ Progress.material p.board at le
    change _ = cut c p - 1 + 1 at hs
    have pos := ht.lt_cut (by omega)
    have bound := cut_le c (applyPly (p.atClock (cut c p - 1)) m)
    omega

end Threat
end Chess
