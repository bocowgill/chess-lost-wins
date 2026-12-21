module

public import ChessPerfectPlay.Chess5154.Reduction

@[expose] public section

/-!
# One integer per repetition key

A table entry counts the starting clocks in 0 through 100 from which the indicated
attacker can force mate in the reduced game. Zero means no attack. Only mate scores
101. The two inequality systems below can be checked separately and admit sparse
witnesses. They make no reference to strategies, histories, or the truth of the conjecture.
-/

namespace Chess
namespace Table

/-- A candidate can depend on the board, turn, rights and legal en-passant moves. -/
def OnKeys (v : Position → ℕ) : Prop :=
  ∀ ⦃p q⦄, SamePosition p q → v p = v q

/-- A reset makes all 100 live clocks good if the continuation works from zero.
A quiet defense is claimable at 99. A quiet attack may mate on ply 100. -/
def across (attacking reset : Bool) (child : ℕ) : ℕ :=
  if reset then if child = 0 then 0 else 100
  else min (if attacking then 100 else 99) (child - 1)

noncomputable def edge (c : Color) (v : Position → ℕ) (p : Position) (m : Ply) : ℕ :=
  open Classical in across (decide (p.turn = c)) (decide (Resets p m)) (v (applyPly p m))

/-- An upper bound only needs one reply at a defending node. A value of 101
is always a valid default for omitted nodes. -/
structure Upper (c : Color) (v : Position → ℕ) : Prop where
  mate : ∀ p, p.turn ≠ c → IsCheckmate p → 101 ≤ v p
  attack : ∀ p, p.turn = c → ∀ m, IsLegalPly p m → edge c v p m ≤ v p
  defend : ∀ p, p.turn ≠ c → HasLegalPly p → ∃ m, IsLegalPly p m ∧ edge c v p m ≤ v p

/-- A lower bound uses one attack and all replies. Omitted nodes may score zero. -/
structure Lower (c : Color) (v : Position → ℕ) : Prop where
  bound : ∀ p, v p ≤ 101
  terminal : ∀ p, ¬HasLegalPly p → 0 < v p → p.turn ≠ c ∧ IsCheckmate p
  attack : ∀ p, p.turn = c → HasLegalPly p → ∃ m, IsLegalPly p m ∧ v p ≤ edge c v p m
  defend : ∀ p, p.turn ≠ c → ∀ m, IsLegalPly p m → v p ≤ edge c v p m

variable {c : Color} {p q : Position} {v : Position → ℕ} {m : Ply}

theorem edge_le (c : Color) (v : Position → ℕ) (p : Position) (m : Ply) :
    edge c v p m ≤ 100 := by
  unfold edge across
  split_ifs <;> omega

theorem edge_iff (c : Color) (v : Position → ℕ) (p : Position) (m : Ply) :
    p.halfmoveClock < edge c v p m ↔
    p.halfmoveClock < 100 ∧
      (p.turn ≠ c → (applyPly p m).halfmoveClock < 100) ∧
      (applyPly p m).halfmoveClock < v (applyPly p m) := by
  by_cases hr : Resets p m
  · simp only [edge, across, decide_eq_true_eq, hr, clock_zero hr, ite_true]
    split_ifs <;> omega
  · by_cases ht : p.turn = c <;> simp [edge, across, hr, ht, clock_succ hr] <;> omega

theorem edge_same (h : OnKeys v) (eq : SamePosition p q) (hl : IsLegalPly p m) :
    edge c v p m = edge c v q m := by
  obtain ⟨_, next, reset⟩ := eq.follow hl
  unfold edge
  rw [eq.2.1, h next]
  congr 1
  simp [reset]

theorem Upper.sound (h : Upper c v) (hw : Threat c p) (hk : p.halfmoveClock ≤ 100) :
    p.halfmoveClock < v p := by
  induction hw with
  | mate ht hm => exact lt_of_lt_of_le (Nat.lt_succ_of_le hk) (h.mate _ ht hm)
  | @attack p m ht hc hl _ ih =>
    have next : (applyPly p m).halfmoveClock ≤ 100 := by
      rcases Progress.step hl with ⟨_, he⟩ | ⟨_, he⟩ <;> omega
    apply lt_of_lt_of_le _ (h.attack p ht m hl)
    exact (edge_iff ..).mpr ⟨hc, fun hn ↦ (hn ht).elim, ih next⟩
  | @defend p ht hc hs quiet _ ih =>
    obtain ⟨m, hl, he⟩ := h.defend p ht hs
    apply lt_of_lt_of_le _ he
    exact (edge_iff ..).mpr ⟨hc, fun _ ↦ quiet m hl, ih m hl (quiet m hl).le⟩

theorem Lower.sound (h : Lower c v) (p : Position) (hk : p.halfmoveClock < v p) :
    Threat c p := by
  by_cases moves : HasLegalPly p
  · by_cases turn : p.turn = c
    · obtain ⟨a, ha, he⟩ := h.attack p turn moves
      obtain ⟨hc, _, hn⟩ := (edge_iff ..).mp (hk.trans_le he)
      have step := Progress.budget_lt hc ha
      exact .attack turn hc ha (h.sound _ hn)
    · have each := fun m hl ↦ (edge_iff ..).mp (hk.trans_le (h.defend p turn m hl))
      have hc := (each moves.choose moves.choose_spec).1
      refine .defend turn hc moves (fun m hl ↦ (each m hl).2.1 turn) ?_
      intro a ha
      have step := Progress.budget_lt hc ha
      exact h.sound _ (each a ha).2.2
  · obtain ⟨ht, hm⟩ := h.terminal _ moves (Nat.zero_le _ |>.trans_lt hk)
    exact .mate ht hm
termination_by Progress.budget 100 p
decreasing_by all_goals exact step

theorem Upper.bounds (h : Upper c v) (keys : OnKeys v) (p : Position) :
    Threat.cut c p ≤ v p := by
  rcases Threat.atCut c p with hzero | hw
  · omega
  · have le := Threat.cut_le c p
    have hs := h.sound hw (by change Threat.cut c p - 1 ≤ 100; omega)
    rw [keys (SamePosition.atClock _ _)] at hs
    change Threat.cut c p - 1 < v p at hs
    omega

theorem Lower.bounds (h : Lower c v) (keys : OnKeys v) (p : Position) :
    v p ≤ Threat.cut c p := by
  by_contra! hlt
  have he := SamePosition.atClock p (Threat.cut c p)
  have hc := h.bound p
  have hw := h.sound _ (show (p.atClock (Threat.cut c p)).halfmoveClock <
      v (p.atClock (Threat.cut c p)) from (keys he).symm ▸ hlt)
  have strict := hw.lt_cut (by change Threat.cut c p ≤ 100; omega)
  rw [Threat.cut_same c he] at strict
  exact (lt_irrefl _ strict)

theorem cut_keys (c : Color) : OnKeys (Threat.cut c) := fun _ _ ↦ Threat.cut_same c

theorem upper_cut (c : Color) : Upper c (Threat.cut c) := by
  constructor
  · intro p ht hm
    have eq := SamePosition.atClock p 100
    have hw : Threat c (p.atClock 100) := .mate ht (eq.mate.mpr hm)
    have h := hw.lt_cut le_rfl
    rw [Threat.cut_same c eq] at h
    exact h
  · intro p ht m hl
    by_contra! bad
    let q := p.atClock (Threat.cut c p)
    have eq : SamePosition q p := SamePosition.atClock _ _
    have move := (eq.legal _).mpr hl
    rw [← edge_same (cut_keys c) eq move] at bad
    obtain ⟨hc, _, hn⟩ := (edge_iff c (Threat.cut c) q m).mp bad
    have hw : Threat c q := .attack ht hc move (Threat.of_lt_cut hn)
    have h := hw.lt_cut hc.le
    rw [Threat.cut_same c eq] at h
    exact lt_irrefl _ h
  · intro p ht hm
    by_contra! bad
    let q := p.atClock (Threat.cut c p)
    have eq : SamePosition q p := SamePosition.atClock _ _
    have aux (a) (ha : IsLegalPly q a) : q.halfmoveClock < edge c (Threat.cut c) q a := by
      rw [edge_same (cut_keys c) eq ha]
      exact bad a ((eq.legal a).mp ha)
    have each := fun a ha ↦ (edge_iff ..).mp (aux a ha)
    obtain ⟨m, hl⟩ := hm
    have move := (eq.legal m).mpr hl
    have hc := (each m move).1
    have hw : Threat c q := .defend ht hc ⟨m, move⟩ (fun a ha ↦ (each a ha).2.1 ht)
      (fun a ha ↦ Threat.of_lt_cut (each a ha).2.2)
    have h := hw.lt_cut hc.le
    rw [Threat.cut_same c eq] at h
    exact lt_irrefl _ h

theorem lower_cut (c : Color) : Lower c (Threat.cut c) := by
  constructor
  · exact Threat.cut_le c
  · intro p hm hpos
    rcases Threat.atCut c p with hz | hw
    · omega
    have eq := SamePosition.atClock p (Threat.cut c p - 1)
    cases hw with
    | mate ht hmate => exact ⟨ht, eq.mate.mp hmate⟩
    | attack _ _ hl => exact (hm ⟨_, (eq.follow hl).1⟩).elim
    | defend _ _ moves => exact (hm ⟨_, (eq.follow moves.choose_spec).1⟩).elim
  · intro p ht hm
    rcases Threat.atCut c p with hz | hw
    · exact ⟨hm.choose, hm.choose_spec, hz ▸ Nat.zero_le _⟩
    have eq := SamePosition.atClock p (Threat.cut c p - 1)
    cases hw with
    | mate hn | defend hn => exact (hn ht).elim
    | @attack _ m _ hc hl next =>
      refine ⟨m, (eq.follow hl).1, ?_⟩
      have bound : (applyPly (p.atClock (Threat.cut c p - 1)) m).halfmoveClock ≤ 100 := by
        rcases Progress.step hl with ⟨_, he⟩ | ⟨_, he⟩ <;> omega
      have good := (edge_iff c (Threat.cut c) _ m).mpr
        ⟨hc, fun hn ↦ (hn ht).elim, next.lt_cut bound⟩
      rw [edge_same (cut_keys c) eq hl] at good
      change Threat.cut c p - 1 < _ at good
      omega
  · intro p ht m hl
    rcases Threat.atCut c p with hz | hw
    · omega
    have eq := SamePosition.atClock p (Threat.cut c p - 1)
    have move := (eq.legal m).mpr hl
    cases hw with
    | mate _ hm => exact (hm.2 ⟨m, move⟩).elim
    | attack own => exact (ht own).elim
    | defend _ hc _ quiet all =>
      have good := (edge_iff c (Threat.cut c) _ m).mpr
        ⟨hc, fun _ ↦ quiet m move, (all m move).lt_cut (quiet m move).le⟩
      rw [edge_same (cut_keys c) eq move] at good
      change Threat.cut c p - 1 < _ at good
      omega

theorem unique (keys : OnKeys v) (hu : Upper c v) (hl : Lower c v) :
    v = Threat.cut c := funext fun p ↦ (hl.bounds keys p).antisymm (hu.bounds keys p)

/-- A board-key upper certificate with zero at the start excludes an attacking win. -/
def Block (c : Color) : Prop := ∃ v, OnKeys v ∧ Upper c v ∧ v initialPosition = 0

theorem block_iff (c : Color) : Block c ↔ ¬Threat c initialPosition := by
  constructor
  · rintro ⟨v, _, hu, hz⟩ hw
    have h := hu.sound hw (by decide)
    exact Nat.not_lt_zero _ (hz ▸ h)
  · intro hn
    refine ⟨_, cut_keys c, upper_cut c, Nat.eq_zero_of_not_pos ?_⟩
    exact fun h ↦ hn (Threat.of_lt_cut h)

theorem draw_iff_blocks :
    WhiteCanAvoidLoss ∧ BlackCanAvoidLoss ↔ Block .black ∧ Block .white := by
  rw [draw_iff_no_threat, block_iff, block_iff]

end Table
end Chess
