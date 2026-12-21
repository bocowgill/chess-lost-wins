module

public import ChessPerfectPlay.Chess5154.Threat

@[expose] public section

/-!
# Exact reduction of the two no-loss predicates

From the empty history, a forcing tree in the smaller game suffices even against
repetition claims. At each step take a move that still works at the latest possible
winning clock. The rank of the repetition key strictly decreases, including on every
legal reply. A prospective third occurrence is therefore impossible as well.

In the converse direction, a defender just needs to keep the attacker out of the
forcing set, claiming under the 50-move rule whenever available. All other draw rules
can only help that defender.
-/

namespace Chess
namespace Threat

variable {c : Color} {p : Position} {g : Game}

/-- The attacker can play using the threshold at the repetition key. -/
theorem choose_attack (h : Threat c p) (hc : p.halfmoveClock ≤ 100) (ht : p.turn = c) :
    ∃ m, IsLegalPly p m ∧ Threat c (applyPly p m) ∧ (applyPly p m).halfmoveClock ≤ 100 ∧
      rank c (applyPly p m) < rank c p := by
  have below := h.lt_cut hc
  have eq := SamePosition.atClock p (cut c p - 1)
  have bound : p.halfmoveClock ≤ (p.atClock (cut c p - 1)).halfmoveClock := by
    change p.halfmoveClock ≤ cut c p - 1
    omega
  rcases atCut c p with hz | hw
  · omega
  cases hw with
  | mate hn | defend hn => exact (hn ht).elim
  | @attack _ m _ clock move next =>
    have le := eq.clock_mono move bound
    have upper : (applyPly (p.atClock (cut c p - 1)) m).halfmoveClock ≤ 100 := by
      rcases Progress.step move with ⟨_, he⟩ | ⟨_, he⟩ <;> omega
    exact ⟨m, (eq.follow move).1, next.lower (eq.follow move).2.1 le,
      le.trans upper, rank_step move clock next⟩

theorem all_replies (h : Threat c p) (hc : p.halfmoveClock ≤ 100) (ht : p.turn ≠ c)
    {m : Ply} (hm : IsLegalPly p m) :
    Threat c (applyPly p m) ∧ (applyPly p m).halfmoveClock < 100 ∧
      rank c (applyPly p m) < rank c p := by
  have below := h.lt_cut hc
  have eq := SamePosition.atClock p (cut c p - 1)
  have move := (eq.legal m).mpr hm
  have le := eq.clock_mono move (by
    change p.halfmoveClock ≤ cut c p - 1
    omega)
  rcases atCut c p with hz | hw
  · omega
  cases hw with
  | mate _ mate => exact (mate.2 ⟨m, move⟩).elim
  | attack own => contradiction
  | defend _ clock _ quiet all =>
    exact ⟨(all m move).lower (eq.follow move).2.1 le, lt_of_le_of_lt le (quiet m move),
      rank_step move clock (all m move)⟩

/-- Every earlier repetition key has a strictly larger rank. No assumption on the
earlier positions is hidden in a board-only state. -/
structure Fresh (c : Color) (g : Game) : Prop where
  tree : Threat c g.current
  clock : g.current.halfmoveClock ≤ 100
  earlier : ∀ p ∈ g.previous, rank c g.current < rank c p

theorem Fresh.once (h : Fresh c g) {n : ℕ} (hn : 2 ≤ n) : ¬g.RepeatedAtLeast n := by
  intro repeated
  obtain ⟨p, hp, eq⟩ := repeated.previous hn
  exact (h.earlier p hp).ne (rank_same c eq).symm

theorem Fresh.extend (h : Fresh c g) {m : Ply} (next : Threat c (applyPly g.current m))
    (clock : (applyPly g.current m).halfmoveClock ≤ 100)
    (lt : rank c (applyPly g.current m) < rank c g.current) : Fresh c (g.play m) := by
  refine ⟨next, clock, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hold
  · exact lt
  · exact lt.trans (h.earlier _ hold)

theorem Fresh.reply (h : Fresh c g) (ht : g.current.turn ≠ c)
    {m : Ply} (hm : IsLegalPly g.current m) : Fresh c (g.play m) ∧
      (applyPly g.current m).halfmoveClock < 100 := by
  obtain ⟨tree, clock, lt⟩ := h.tree.all_replies h.clock ht hm
  exact ⟨h.extend tree clock.le lt, clock⟩

theorem Fresh.no_claim (h : Fresh c g) (ht : g.current.turn ≠ c) (live : Live g) :
    ¬CanClaimDraw g := by
  rintro ((now | ⟨m, hm, later⟩) | (clock | ⟨m, hm, clock⟩))
  · exact h.once (by decide) now
  · exact (h.reply ht hm).1.once (by decide) later
  · have noMate : ¬IsCheckmate g.current := fun hx ↦ live ⟨_, .checkmate hx⟩
    exact (h.tree.clock noMate).not_ge clock
  · exact (h.reply ht hm).2.not_ge clock

theorem Fresh.automatic (h : Fresh c g) {o : Outcome}
    (res : AutomaticOutcome g o) : o = .win c := by
  cases res with
  | checkmate hm => exact congrArg Outcome.win (h.tree.turn_of_mate hm)
  | stalemate hs => exact (h.tree.not_stale hs).elim
  | deadPosition hd => exact (h.tree.not_dead hd).elim
  | fivefoldRepetition _ rep => exact (h.once (by decide) rep).elim
  | seventyFiveMoveRule _ clock => exact (Nat.not_le_of_gt (lt_of_le_of_lt h.clock
      (show 100 < 150 by decide)) clock).elim

theorem wins (h : Threat c initialPosition) : Wins c := by
  apply Region.sound (I := Fresh c)
  constructor
  · exact ⟨h, Nat.zero_le 100, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  · exact fun h ↦ h.automatic
  · intro g hi hl ht
    obtain ⟨m, hm, hw, hc, lt⟩ := hi.tree.choose_attack hi.clock ht
    exact ⟨.play m, ⟨hl, hm⟩, hi.extend hw hc lt⟩
  · intro g a hi ht ha
    cases a with
    | claimDraw => exact (hi.no_claim ht ha.live ha.2).elim
    | play m => exact (hi.reply ht ha.2).1

/-- The defender can claim on its turn. The attacker must receive a clock below 100. -/
def Defense (c : Color) (g : Game) : Prop :=
  ¬Threat c g.current ∧ (g.current.turn ≠ c ∨ g.current.halfmoveClock < 100)

theorem avoids (h : ¬Threat c initialPosition) : Avoids c.other := by
  apply Region.sound (I := Defense c)
  constructor
  · exact ⟨h, .inr (by decide)⟩
  · intro g o hi ha
    simp only [Color.other_other]
    cases ha with
    | checkmate mate =>
      intro eq
      have ne : g.current.turn ≠ c := by
        have ht := Outcome.win.inj eq
        intro bad
        rw [bad] at ht
        cases c <;> contradiction
      exact hi.1 (.mate ne mate)
    | _ => exact fun h ↦ by contradiction
  · intro g hi live ht
    by_cases claim : CanClaimFiftyMove g
    · exact ⟨.claimDraw, ⟨live, .inr claim⟩, fun h ↦ by contradiction⟩
    have hc : g.current.halfmoveClock < 100 := Nat.lt_of_not_ge fun k ↦ claim (.inl k)
    have quiet : ∀ m, IsLegalPly g.current m → (applyPly g.current m).halfmoveClock < 100 :=
      fun m hm ↦ Nat.lt_of_not_ge fun k ↦ claim (.inr ⟨m, hm, k⟩)
    have ne : g.current.turn ≠ c := by rw [ht]; cases c <;> decide
    have escape : ∃ m, IsLegalPly g.current m ∧ ¬Threat c (applyPly g.current m) := by
      by_contra! bad
      exact hi.1 (.defend ne hc live.hasMove quiet bad)
    obtain ⟨m, hm, safe⟩ := escape
    exact ⟨.play m, ⟨live, hm⟩, safe, .inr (quiet m hm)⟩
  · intro g a hi hn hl
    cases a with
    | claimDraw => exact fun h ↦ by contradiction
    | play m =>
      have own : g.current.turn = c := by
        have turn := congrArg Color.other (Color.other_of_ne hn)
        simpa using turn
      have clock := hi.2.resolve_left (not_not.mpr own)
      have next : (g.play m).current.turn ≠ c := by
        change g.current.turn.other ≠ c
        rw [own]
        cases c <;> decide
      exact ⟨fun hw ↦ hi.1 (.attack own clock hl.2 hw), .inl next⟩

theorem avoids_iff (c : Color) : Avoids c.other ↔ ¬Threat c initialPosition :=
  ⟨fun ha h ↦ h.wins.excludes ha, avoids⟩

theorem wins_iff (c : Color) : Wins c ↔ Threat c initialPosition :=
  ⟨fun hw ↦ Classical.byContradiction fun hn ↦ hw.excludes (avoids hn), wins⟩

end Threat

/-- Exact chess reduction. Neither negation is assumed or proved here. -/
theorem draw_iff_no_threat :
    WhiteCanAvoidLoss ∧ BlackCanAvoidLoss ↔
      ¬Threat .black initialPosition ∧ ¬Threat .white initialPosition := by
  rw [white_avoids, black_avoids]
  exact and_congr (Threat.avoids_iff .black) (Threat.avoids_iff .white)

end Chess
