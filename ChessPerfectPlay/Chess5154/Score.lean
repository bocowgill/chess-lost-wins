module

public import ChessPerfectPlay.Chess5154.Table
public import ChessPerfectPlay.Chess5154.Moves

@[expose] public section

/-!
# A single signed recurrence on repetition keys

Use the side-to-move perspective. At a quiet edge negate the child score and move
one step towards zero. On a reset only the sign matters. The two entries of the
unsigned table can be recovered from the positive and negative parts. Checkmate
has score -101, while a nonterminal score always lies between -100 and 100.
-/

namespace Chess

@[simp] theorem Color.other_ne (c : Color) : c.other ≠ c := by cases c <;> decide

/-- The two attacks are disjoint even on raw positions. -/
theorem Threat.exclusive {c : Color} {p : Position} (h : Threat c p) : ¬Threat c.other p := by
  induction h with
  | mate ht hm =>
    intro enemy
    have h₁ := enemy.turn_of_mate hm
    rw [Color.other_of_ne ht] at h₁
    exact c.other_ne h₁.symm
  | @attack p m ht _ hl _ ih =>
    intro enemy
    cases enemy with
    | mate _ mate => exact mate.2 ⟨m, hl⟩
    | attack ht' => exact c.other_ne (ht'.symm.trans ht)
    | defend _ _ _ _ all => exact ih (all m hl)
  | @defend p ht _ _ _ _ ih =>
    intro enemy
    have e := congrArg Color.other (Color.other_of_ne ht)
    rw [Color.other_other] at e
    cases enemy with
    | mate | defend => contradiction
    | attack _ _ hl next => exact ih _ hl next

namespace Score

variable {c : Color} {p q : Position} {z : Position → ℤ} {m : Ply}

theorem positive_iff (c : Color) (p : Position) :
    0 < Threat.cut c p ↔ Threat c (p.atClock 0) := by
  rw [Threat.cut_iff c (p := p.atClock 0) (by exact Nat.zero_le _),
    Threat.cut_same c (SamePosition.atClock _ _)]
  rfl

theorem disjoint (c : Color) (p : Position) :
    Threat.cut c p = 0 ∨ Threat.cut c.other p = 0 := by
  by_contra! h
  have a := (positive_iff c p).mp (Nat.pos_of_ne_zero h.1)
  have b := (positive_iff c.other p).mp (Nat.pos_of_ne_zero h.2)
  exact a.exclusive b

theorem own_bound (p : Position) : Threat.cut p.turn p ≤ 100 := by
  by_cases hm : HasLegalPly p
  · obtain ⟨m, _, h⟩ := (Table.lower_cut p.turn).attack _ rfl hm
    exact h.trans (Table.edge_le ..)
  · by_contra! bad
    exact ((Table.lower_cut p.turn).terminal p hm (by omega)).1 rfl

/-- Signed clock threshold for the player to move. -/
noncomputable def score (p : Position) : ℤ :=
  (Threat.cut p.turn p : ℤ) - Threat.cut p.turn.other p

/-- The score of a move from the successor's point of view back to its parent. -/
def back (reset : Bool) (child : ℤ) : ℤ :=
  if reset then
    if child < 0 then 100 else if 0 < child then -100 else 0
  else if child < 0 then -child - 1 else if 0 < child then 1 - child else 0

def offer (z : Position → ℤ) (p : Position) (m : Ply) : ℤ :=
  back (Exec.reset p m) (z (Exec.play p m))

def part (c : Color) (z : Position → ℤ) (p : Position) : ℕ :=
  if p.turn = c then (z p).toNat else (-z p).toNat

theorem part_score (c : Color) : part c score = Threat.cut c := by
  funext p
  have hd := disjoint p.turn p
  unfold part score
  split
  · rename_i ht
    subst c
    omega
  · rename_i ht
    rw [Color.other_of_ne ht] at hd ⊢
    omega

private theorem back_pos {x : ℤ} (lo : -101 ≤ x) (r : Bool) :
    (back r x).toNat = Table.across true r (-x).toNat := by
  cases r <;> simp only [back, Table.across] <;> split_ifs <;> omega

private theorem back_neg {x : ℤ} (hi : x ≤ 100) (r : Bool) :
    (-back r x).toNat = Table.across false r x.toNat := by
  cases r <;> simp only [back, Table.across] <;> split_ifs <;> omega

theorem attacker_edge (ht : p.turn = c) (h : -101 ≤ z (applyPly p m)) :
    Table.edge c (part c z) p m = (offer z p m).toNat := by
  unfold Table.edge offer
  rw [Exec.play_eq, back_pos h, part, ite_eq_right (show (applyPly p m).turn ≠ c by
    change p.turn.other ≠ c
    rw [ht]
    exact c.other_ne)]
  simp [ht]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp)

theorem defender_edge (ht : p.turn ≠ c) (h : z (applyPly p m) ≤ 100) :
    Table.edge c (part c z) p m = (-offer z p m).toNat := by
  unfold Table.edge offer
  rw [Exec.play_eq, back_neg h, part, ite_eq_left (show (applyPly p m).turn = c from
    Color.other_of_ne ht)]
  simp [ht]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp)

/-- Local score equations, using only legal board moves and tests on the current position. -/
structure Equations (z : Position → ℤ) : Prop where
  bounds : ∀ p, -101 ≤ z p ∧ z p ≤ 100
  key : ∀ ⦃p q⦄, SamePosition p q → z p = z q
  terminal : ∀ p, ¬HasLegalPly p → z p = if Exec.inCheck p.board p.turn then -101 else 0
  upper : ∀ p m, IsLegalPly p m → offer z p m ≤ z p
  attain : ∀ p, HasLegalPly p → ∃ m, IsLegalPly p m ∧ z p ≤ offer z p m

theorem bounds (p : Position) : -101 ≤ score p ∧ score p ≤ 100 := by
  have h := own_bound p
  have k := Threat.cut_le p.turn.other p
  unfold score
  omega

theorem edge_own (p : Position) (m : Ply) :
    Table.edge p.turn (Threat.cut p.turn) p m = (offer score p m).toNat := by
  rw [← part_score p.turn, attacker_edge rfl (bounds _).1]

theorem edge_other (p : Position) (m : Ply) :
    Table.edge p.turn.other (Threat.cut p.turn.other) p m = (-offer score p m).toNat := by
  rw [← part_score p.turn.other, defender_edge (Ne.symm p.turn.other_ne) (bounds _).2]

theorem equations : Equations score := by
  constructor
  · exact bounds
  · intro p q eq
    unfold score
    rw [eq.2.1, Threat.cut_same _ eq, Threat.cut_same _ eq]
  · intro p hn
    have l := (Table.lower_cut p.turn).terminal p hn
    have r := (Table.lower_cut p.turn.other).terminal p hn
    have hz : Threat.cut p.turn p = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦ (l h).1 rfl
    unfold score
    rw [hz]
    split
    · rename_i h
      have hu := (Table.upper_cut p.turn.other).mate p (Ne.symm p.turn.other_ne)
        ⟨(Exec.inCheck_iff ..).mp h, hn⟩
      have hb := Threat.cut_le p.turn.other p
      omega
    · rename_i h
      have hz' : Threat.cut p.turn.other p = 0 :=
        Nat.eq_zero_of_not_pos fun k ↦ h ((Exec.inCheck_iff ..).mpr (r k).2.1)
      omega
  · intro p m hl
    have u := (Table.upper_cut p.turn).attack p rfl m hl
    have d := (Table.lower_cut p.turn.other).defend p (Ne.symm p.turn.other_ne) m hl
    rw [edge_own] at u
    rw [edge_other] at d
    rw [show score p = (Threat.cut p.turn p : ℤ) - Threat.cut p.turn.other p from rfl]
    omega
  · intro p hm
    by_cases pos : 0 < Threat.cut p.turn p
    · obtain ⟨m, hl, hlow⟩ := (Table.lower_cut p.turn).attack p rfl hm
      rw [edge_own] at hlow
      refine ⟨m, hl, ?_⟩
      rw [show score p = (Threat.cut p.turn p : ℤ) - Threat.cut p.turn.other p from rfl]
      omega
    · obtain ⟨m, hl, hu⟩ :=
        (Table.upper_cut p.turn.other).defend p (Ne.symm p.turn.other_ne) hm
      rw [edge_other] at hu
      refine ⟨m, hl, ?_⟩
      rw [show score p = (Threat.cut p.turn p : ℤ) - Threat.cut p.turn.other p from rfl]
      omega

theorem Equations.identify (h : Equations z) (c : Color) : part c z = Threat.cut c := by
  apply Table.unique
  · intro p q eq
    simp only [part, eq.2.1, h.key eq]
  · constructor
    · intro p ht hm
      have term := h.terminal p hm.2
      rw [ite_eq_left ((Exec.inCheck_iff ..).mpr hm.1)] at term
      simp [part, ht, term]
    · intro p ht m hl
      have le := h.upper p m hl
      rw [attacker_edge ht (h.bounds _).1, part, ite_eq_left ht]
      omega
    · intro p ht hm
      obtain ⟨m, hl, le⟩ := h.attain p hm
      refine ⟨m, hl, ?_⟩
      rw [defender_edge ht (h.bounds _).2, part, ite_eq_right ht]
      omega
  · constructor
    · intro p
      have := h.bounds p
      unfold part
      split <;> omega
    · intro p hn pos
      have term := h.terminal p hn
      split at term
      · rename_i hc
        refine ⟨?_, (Exec.inCheck_iff ..).mp hc, hn⟩
        intro ht
        simp [part, ht, term] at pos
      · simp [part, term] at pos
    · intro p ht hm
      obtain ⟨m, hl, le⟩ := h.attain p hm
      refine ⟨m, hl, ?_⟩
      rw [attacker_edge ht (h.bounds _).1, part, ite_eq_left ht]
      omega
    · intro p ht m hl
      have le := h.upper p m hl
      rw [defender_edge ht (h.bounds _).2, part, ite_eq_right ht]
      omega

theorem Equations.unique (h : Equations z) : z = score := by
  funext p
  unfold score
  rw [← h.identify p.turn, ← h.identify p.turn.other, part, part,
      ite_eq_left rfl, ite_eq_right (Ne.symm p.turn.other_ne)]
  omega

theorem unique_solution : ∃! z, Equations z := ⟨score, equations, fun _ h ↦ h.unique⟩

theorem white_win : Wins .white ↔ 0 < score initialPosition := by
  rw [Threat.wins_iff, ← show initialPosition.atClock 0 = initialPosition from rfl,
    ← positive_iff, ← part_score]
  change 0 < (score initialPosition).toNat ↔ 0 < score initialPosition
  omega

theorem black_win : Wins .black ↔ score initialPosition < 0 := by
  rw [Threat.wins_iff, ← show initialPosition.atClock 0 = initialPosition from rfl,
    ← positive_iff, ← part_score]
  change 0 < (-score initialPosition).toNat ↔ score initialPosition < 0
  omega

theorem draw : WhiteCanAvoidLoss ∧ BlackCanAvoidLoss ↔ score initialPosition = 0 := by
  rw [draw_iff_no_threat, ← Threat.wins_iff, ← Threat.wins_iff, white_win, black_win]
  omega

theorem trichotomy : Wins .white ∨ (WhiteCanAvoidLoss ∧ BlackCanAvoidLoss) ∨ Wins .black := by
  rw [white_win, black_win, draw]
  omega

end Score
end Chess
