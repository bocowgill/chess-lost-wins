module

public import ChessPerfectPlay.Chess5154.Policy

@[expose] public section

/-!
# Optimality of the same policy for both seats

A single player-to-move program suffices. It consults a key for its move and a single
additional bit for claims. The opposing policy may depend on the entire game. Neither
the program nor the proof uses a presumption about the value of the initial position.
-/

namespace Chess.Exec

open Score

variable {c : Color} {p : Position} {m : Ply} {g : Game}

theorem optimal_edges (hm : HasLegalPly p) :
    Table.edge p.turn (Threat.cut p.turn) p (pick p) = Threat.cut p.turn p ∧
    Table.edge p.turn.other (Threat.cut p.turn.other) p (pick p) = Threat.cut p.turn.other p := by
  rw [edge_own, edge_other, (pick_optimal hm).2]
  have mine := congrFun (part_score p.turn) p
  have theirs := congrFun (part_score p.turn.other) p
  simp only [part, ite_eq_right (Ne.symm p.turn.other_ne)] at mine theirs
  exact ⟨mine, theirs⟩

theorem attack_optimal (hi : Threat.Fresh c g) (live : Live g) (ht : g.current.turn = c) :
    Preserves (Threat.Fresh c) (fun o ↦ o = .win c) g (policy g) := by
  subst c
  let p := g.current
  let c := p.turn
  have pos := hi.tree.lt_cut hi.clock
  have e : 0 < score p := by
    have h := congrFun (part_score p.turn) p
    rw [part, ite_eq_left rfl] at h
    change p.halfmoveClock < Threat.cut p.turn p at pos
    omega
  have hp : policy g = .play (pick p) := by
    simp [policy, evaluate_eq, show ¬score g.current ≤ 0 from e.not_ge, p]
  rw [hp]
  have hl := (pick_optimal live.hasMove).1
  have edge := (optimal_edges live.hasMove).1
  let q := p.atClock (Threat.cut c p - 1)
  have eq : SamePosition q p := SamePosition.atClock _ _
  have move := (eq.legal _).mpr hl
  have lt : q.halfmoveClock < Table.edge c (Threat.cut c) q (pick p) := by
    rw [Table.edge_same (Table.cut_keys c) eq move]
    change p.halfmoveClock < Threat.cut c p at pos
    change Table.edge c (Threat.cut c) p (pick p) = Threat.cut c p at edge
    rw [edge]
    change Threat.cut c p - 1 < Threat.cut c p
    omega
  obtain ⟨clock, _, child⟩ := (Table.edge_iff ..).mp lt
  have tree := Threat.of_lt_cut child
  have le : p.halfmoveClock ≤ q.halfmoveClock := by
    change p.halfmoveClock < Threat.cut c p at pos
    change p.halfmoveClock ≤ Threat.cut c p - 1
    omega
  have mono := eq.clock_mono move le
  have limit : (applyPly q (pick p)).halfmoveClock ≤ 100 := by
    have bound := Threat.cut_le c (applyPly q (pick p))
    omega
  exact hi.extend (tree.lower (eq.follow move).2.1 mono)
    (mono.trans limit) (Threat.rank_step move clock tree)

/-- The enemy threshold fits within the elapsed clock. At enemy turns we need
it strictly below 100 because only the enemy can claim there. -/
structure Protected (enemy : Color) (p : Position) : Prop where
  safe : Threat.cut enemy p ≤ p.halfmoveClock
  cap : Threat.cut enemy p ≤ 100
  strict : p.turn = enemy → Threat.cut enemy p ≤ 99

theorem Protected.zero (h : Threat.cut c p = 0) : Protected c p :=
  ⟨by omega, by omega, fun _ ↦ by omega⟩

theorem Protected.terminal (h : Protected c g.current) {o : Outcome}
    (ha : AutomaticOutcome g o) : o ≠ .win c := by
  cases ha with
  | checkmate hm =>
    intro eq
    have ht := Outcome.win.inj eq
    have ne : g.current.turn ≠ c := ht ▸ Ne.symm g.current.turn.other_ne
    have lo := (Table.upper_cut c).mate _ ne hm
    exact (show ¬101 ≤ 100 by decide) (lo.trans h.cap)
  | _ => exact fun he ↦ by contradiction

theorem Protected.enemy_move (h : Protected c p) (ht : p.turn = c) (hl : IsLegalPly p m) :
    Protected c (applyPly p m) := by
  have he := (Table.upper_cut c).attack p ht m hl
  have lim := h.strict ht
  have safe := h.safe
  have next : (applyPly p m).turn ≠ c := by
    change p.turn.other ≠ c
    rw [ht]
    exact c.other_ne
  refine ⟨?_, ?_, fun e ↦ (next e).elim⟩ <;>
    by_cases hr : Resets p m <;>
    simp [Table.edge, Table.across, ht, hr] at he <;>
    first | (rw [clock_zero hr]; split_ifs at he <;> omega) |
      (rw [clock_succ hr]; omega) | (split_ifs at he <;> omega) | omega

private theorem positive_child (hm : HasLegalPly p) (positive : 0 < score p) :
    Threat.cut p.turn.other (applyPly p (pick p)) = 0 := by
  have win : 0 < offer score p (pick p) := by rw [(pick_optimal hm).2]; exact positive
  have neg : score (applyPly p (pick p)) < 0 := by
    unfold offer at win
    rw [play_eq] at win
    unfold back at win
    split_ifs at win <;> omega
  have he := congrFun (part_score p.turn.other) (applyPly p (pick p))
  rw [part, ite_eq_left (show (applyPly p (pick p)).turn = p.turn.other from rfl)] at he
  omega

theorem Protected.own_move (h : Protected c g.current) (live : Live g)
    (ht : g.current.turn ≠ c) :
    Preserves (fun j ↦ Protected c j.current) (fun o ↦ o ≠ .win c) g (policy g) := by
  unfold policy
  rw [evaluate_eq]
  split
  · exact fun e ↦ by contradiction
  · rename_i decline
    have he := Color.other_of_ne ht
    by_cases good : 0 < score g.current
    · have hz := positive_child live.hasMove good
      rw [he] at hz
      exact Protected.zero hz
    have no : ¬CanClaimFiftyMove g := by
      intro hcl
      exact decline (Bool.and_eq_true_iff.mpr ⟨(claimable_iff g).mpr hcl,
        decide_eq_true (le_of_not_gt good)⟩)
    have clk : g.current.halfmoveClock < 100 := Nat.lt_of_not_ge fun b ↦ no (.inl b)
    have nxt : (applyPly g.current (pick g.current)).halfmoveClock < 100 :=
      Nat.lt_of_not_ge fun b ↦ no (.inr ⟨_, (pick_optimal live.hasMove).1, b⟩)
    have le : Threat.cut c (applyPly g.current (pick g.current)) ≤
        (applyPly g.current (pick g.current)).halfmoveClock := by
      by_contra! bad
      have strict := (Table.edge_iff c (Threat.cut c) g.current (pick g.current)).mpr
        ⟨clk, fun _ ↦ nxt, bad⟩
      have hbest := (optimal_edges live.hasMove).2
      rw [he] at hbest
      rw [hbest] at strict
      exact strict.not_ge h.safe
    exact ⟨le, le.trans nxt.le, fun _ ↦ le.trans (Nat.le_of_lt_succ nxt)⟩

/-- A guarantee against an opponent which is free to use the entire history. -/
def Guarantees (c : Color) (P : Outcome → Prop) : Prop :=
  ∀ ⦃w b⦄, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat c w b = policy → ∀ ⦃o⦄, ResultsIn w b .initial o → P o

private theorem by_region {I : Game → Prop} {P : Outcome → Prop} (start : I .initial)
    (terminal : ∀ {g o}, I g → AutomaticOutcome g o → P o)
    (own : ∀ {g}, I g → Live g → g.current.turn = c → Preserves I P g (policy g))
    (opp : ∀ {g a}, I g → g.current.turn ≠ c → IsLegalAction g a → Preserves I P g a) :
    Guarantees c P := by
  intro w b _ _ selected o outcome
  have step (g : Game) (hi : I g) (a : Action) (ha : selectedAction w b g = a)
      (hl : IsLegalAction g a) : Preserves I P g a := by
    by_cases turn : g.current.turn = c
    · have eq : selectedAction w b g = policy g := by
        subst c
        exact (show selectedAction w b g = seat g.current.turn w b g by
          cases ht : g.current.turn <;> simp [seat, selectedAction, ht]).trans (congrFun selected g)
      rw [← ha, eq]
      exact own hi hl.live turn
    · exact opp hi turn hl
  suffices safe : ∀ {g o}, ResultsIn w b g o → I g → P o from safe outcome start
  intro g a res
  induction res with
  | automatic ht => exact fun hi ↦ terminal hi ht
  | claimDraw ha hl => exact fun hi ↦ step _ hi _ ha hl
  | play ha hl _ ih => exact fun hi ↦ ih (step _ hi _ ha hl)

theorem realizes_win (h : Wins c) : Guarantees c (fun o ↦ o = .win c) := by
  have tree := (Threat.wins_iff c).mp h
  refine by_region (I := Threat.Fresh c) ?_ ?_ ?_ ?_
  · exact ⟨tree, Nat.zero_le 100, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  · exact fun hi ↦ hi.automatic
  · exact fun hi hl ht ↦ attack_optimal hi hl ht
  · intro g a hi ht ha
    cases a with
    | claimDraw => exact (hi.no_claim ht ha.live ha.2).elim
    | play m => exact (hi.reply ht ha.2).1

theorem realizes_nonloss (h : Avoids c.other) :
    Guarantees c.other (fun o ↦ o ≠ .win c) := by
  have no := (Threat.avoids_iff c).mp h
  have hz : Threat.cut c initialPosition = 0 :=
    Nat.eq_zero_of_not_pos fun hpos ↦ no (Threat.of_lt_cut hpos)
  refine by_region (I := fun g ↦ Protected c g.current) ?_ ?_ ?_ ?_
  · exact Protected.zero hz
  · exact fun h ↦ h.terminal
  · intro g hi hl turn
    exact hi.own_move hl (by rw [turn]; exact c.other_ne)
  · intro g a hi ht ha
    cases a with
    | claimDraw => exact fun e ↦ by contradiction
    | play m =>
      have turn : g.current.turn = c := by
        have eq := congrArg Color.other (Color.other_of_ne ht)
        simpa using eq
      exact hi.enemy_move turn ha.2

/-- Both seats of this one policy meet the best attainable guarantee, regardless
of which outcome turns out to hold. -/
theorem optimal (c : Color) :
    (Wins c → Guarantees c (fun o ↦ o = .win c)) ∧
    (Avoids c → Guarantees c (fun o ↦ o ≠ .win c.other)) := by
  refine ⟨realizes_win, ?_⟩
  simpa only [Color.other_other] using (realizes_nonloss (c := c.other))

theorem self_play_unique : ∃! o, ResultsIn policy policy .initial o :=
  legal_result (policy_legal _) (policy_legal _) .initial

/-- This equivalence uses the proved guarantees against all opponents. Observing
a draw between two arbitrary engines would be insufficient. -/
theorem self_play_iff :
    ResultsIn policy policy .initial .draw ↔ WhiteCanAvoidLoss ∧ BlackCanAvoidLoss := by
  have hw := policy_legal .white
  have hb := policy_legal .black
  constructor
  · intro draw
    rcases Score.trichotomy with win | both | win
    · cases realizes_win win hw hb rfl draw
    · exact both
    · cases realizes_win win hw hb rfl draw
  · rintro ⟨white, black⟩
    obtain ⟨o, ho, _⟩ := self_play_unique
    have w := (optimal .white).2 (white_avoids.mp white) hw hb rfl ho
    have b := (optimal .black).2 (black_avoids.mp black) hw hb rfl ho
    cases o with
    | draw => exact ho
    | win x => cases x <;> first | exact (w rfl).elim | exact (b rfl).elim

end Chess.Exec
