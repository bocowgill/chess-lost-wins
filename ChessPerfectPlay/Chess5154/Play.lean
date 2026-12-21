module

public import ChessPerfectPlay.Chess5154.Progress

@[expose] public section

/-!
# Legal play in the frozen chess model

This file proves that the strategy domains are inhabited, results exist and are unique,
and a closed region of histories suffices for a one-sided strategy guarantee.
-/

namespace Chess

@[simp] theorem Color.other_other (c : Color) : c.other.other = c := by cases c <;> rfl

theorem Color.other_of_ne {c d : Color} (h : c ≠ d) : c.other = d := by
  cases c <;> cases d <;> first | rfl | contradiction

/-- Play continues until an automatic result or a successful claim. -/
def Live (g : Game) : Prop := ¬∃ o, AutomaticOutcome g o

theorem Live.hasMove {g : Game} (h : Live g) : HasLegalPly g.current := by
  by_contra hn
  by_cases hc : InCheck g.current.board g.current.turn
  · exact h ⟨_, .checkmate ⟨hc, hn⟩⟩
  · exact h ⟨_, .stalemate ⟨hc, hn⟩⟩

theorem Live.clock {g : Game} (h : Live g) : g.current.halfmoveClock < 150 := by
  by_contra! hc
  exact h ⟨_, .seventyFiveMoveRule (fun hm ↦ h ⟨_, .checkmate hm⟩) hc⟩

theorem Live.hasAction {g : Game} (h : Live g) : ∃ a, IsLegalAction g a := by
  obtain ⟨m, hm⟩ := h.hasMove
  exact ⟨.play m, h, hm⟩

theorem IsLegalAction.live {g : Game} {a : Action} (h : IsLegalAction g a) : Live g := by
  cases a <;> exact h.1

/-- An off-policy fallback defined even on games outside the legal domain. -/
noncomputable def fallback (g : Game) : Action :=
  open Classical in if h : Live g then h.hasAction.choose else .claimDraw

theorem fallback_legal (c : Color) : IsLegalStrategy c fallback := by
  intro g _ _ hl
  change Live g at hl
  unfold fallback
  rw [dite_eq_left hl]
  exact (Live.hasAction hl).choose_spec

theorem AutomaticOutcome.unique {g : Game} {u v : Outcome} (h : AutomaticOutcome g u)
    (k : AutomaticOutcome g v) : u = v := by
  have win : ∀ {o}, AutomaticOutcome g o → IsCheckmate g.current →
      o = .win g.current.turn.other := by
    intro o res mate
    cases res with
    | checkmate => rfl
    | stalemate hs => exact (hs.1 mate.1).elim
    | deadPosition hd => exact (hd _ .refl mate).elim
    | fivefoldRepetition hn _ | seventyFiveMoveRule hn _ => exact (hn mate).elim
  by_cases hm : IsCheckmate g.current
  · exact (win h hm).trans (win k hm).symm
  cases h <;> cases k <;> first | rfl | contradiction

theorem ResultsIn.unique {w b : Strategy} {g : Game} {u v : Outcome}
    (h : ResultsIn w b g u) (k : ResultsIn w b g v) : u = v := by
  induction h with
  | automatic ha =>
    cases k with
    | automatic hb => exact ha.unique hb
    | claimDraw _ hl | play _ hl _ => exact (hl.live ⟨_, ha⟩).elim
  | claimDraw hs hl =>
    cases k with
    | automatic ha => exact (hl.live ⟨_, ha⟩).elim
    | claimDraw => rfl
    | play ht _ _ => cases hs.symm.trans ht
  | play hs hl _ ih =>
    cases k with
    | automatic ha => exact (hl.live ⟨_, ha⟩).elim
    | claimDraw ht _ => cases hs.symm.trans ht
    | play ht _ next =>
      cases Action.play.inj (hs.symm.trans ht)
      exact ih next

theorem selected_legal {w b : Strategy} (hw : IsLegalStrategy .white w)
    (hb : IsLegalStrategy .black b) {g : Game} (hr : Reachable g) (hl : Live g) :
    IsLegalAction g (selectedAction w b g) := by
  unfold selectedAction
  cases ht : g.current.turn with
  | white => exact hw g hr ht hl
  | black => exact hb g hr ht hl

/-- Every legal prefix uses up part of the initial automatic-clock budget. -/
theorem Reachable.budget {g : Game} (h : Reachable g) :
    g.previous.length + Progress.budget 150 g.current ≤ 19050 := by
  induction h with
  | initial =>
    change 0 + Progress.budget 150 initialPosition ≤ 19050
    rw [Progress.initial_budget]
  | @play g m hr hl ih =>
    change (g.current :: g.previous).length +
      Progress.budget 150 (applyPly g.current m) ≤ 19050
    rw [List.length_cons]
    have := Progress.budget_lt hl.live.clock hl.2
    omega

theorem result_exists {w b : Strategy} (hw : IsLegalStrategy .white w)
    (hb : IsLegalStrategy .black b) (g : Game) (hr : Reachable g) :
    ∃ o, ResultsIn w b g o := by
  by_cases terminal : ∃ o, AutomaticOutcome g o
  · obtain ⟨o, ho⟩ := terminal
    exact ⟨o, .automatic ho⟩
  have hl := selected_legal hw hb hr terminal
  cases hs : selectedAction w b g with
  | claimDraw =>
    rw [hs] at hl
    exact ⟨_, .claimDraw hs hl⟩
  | play m =>
    rw [hs] at hl
    have step := Progress.budget_lt hl.live.clock hl.2
    obtain ⟨o, ho⟩ := result_exists hw hb (g.play m) (.play hr hl)
    exact ⟨o, .play hs hl ho⟩
termination_by Progress.budget 150 g.current
decreasing_by exact step

/-- The actual strategy-pair quantifiers have one unambiguous, finite outcome. -/
theorem legal_result {w b : Strategy} (hw : IsLegalStrategy .white w)
    (hb : IsLegalStrategy .black b) {g : Game} (hr : Reachable g) :
    ∃! o, ResultsIn w b g o := by
  obtain ⟨o, ho⟩ := result_exists hw hb g hr
  exact ⟨o, ho, fun _ hx ↦ hx.unique ho⟩

/-- The color's own entry in the ordered pair of strategies. -/
def seat (c : Color) (w b : Strategy) : Strategy :=
  Color.casesOn c w b

/-- A fixed legal policy against all legal replies, including a witness of the result. -/
def Forces (c : Color) (pay : Outcome → Prop) : Prop :=
  ∃ s, IsLegalStrategy c s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat c w b = s → ∃ o, ResultsIn w b .initial o ∧ pay o

def Avoids (c : Color) : Prop := Forces c (fun o ↦ o ≠ .win c.other)

def Wins (c : Color) : Prop := Forces c (fun o ↦ o = .win c)

theorem white_avoids : WhiteCanAvoidLoss ↔ Avoids .white := by
  constructor
  · rintro ⟨s, h, t⟩
    refine ⟨s, h, fun w b _ hb eq ↦ ?_⟩
    change w = s at eq
    subst w
    exact t b hb
  · rintro ⟨s, h, t⟩
    exact ⟨s, h, fun b hb ↦ t s b h hb rfl⟩

theorem black_avoids : BlackCanAvoidLoss ↔ Avoids .black := by
  constructor
  · rintro ⟨s, h, t⟩
    refine ⟨s, h, fun w b hw _ eq ↦ ?_⟩
    change b = s at eq
    subst b
    exact t w hw
  · rintro ⟨s, h, t⟩
    exact ⟨s, h, fun w hw ↦ t w s hw h rfl⟩

theorem Forces.meet {c : Color} {P Q : Outcome → Prop}
    (u : Forces c P) (v : Forces c.other Q) : ∃ o, P o ∧ Q o := by
  obtain ⟨s, hs, hu⟩ := u
  obtain ⟨t, ht, hv⟩ := v
  have aux : ∃ w b, IsLegalStrategy .white w ∧ IsLegalStrategy .black b ∧
      seat c w b = s ∧ seat c.other w b = t := by
    cases c with
    | white => exact ⟨s, t, hs, ht, rfl, rfl⟩
    | black => exact ⟨t, s, ht, hs, rfl, rfl⟩
  obtain ⟨w, b, hw, hb, e₁, e₂⟩ := aux
  obtain ⟨a, ha, pa⟩ := hu w b hw hb e₁
  obtain ⟨d, hd, qd⟩ := hv w b hw hb e₂
  exact ⟨a, pa, hd.unique ha ▸ qd⟩

theorem Wins.excludes {c : Color} (h : Wins c) : ¬Avoids c.other := by
  intro a
  obtain ⟨o, ho, hn⟩ := Forces.meet h a
  exact hn (by simpa using ho)

/-- Local obligation after the chosen action. A claim ends play on the spot. -/
def Preserves (I : Game → Prop) (P : Outcome → Prop) (g : Game) : Action → Prop
  | .play m => I (g.play m)
  | .claimDraw => P .draw

/-- No restrictions are imposed on an opponent except those in the frozen model. -/
structure Region (c : Color) (P : Outcome → Prop) (I : Game → Prop) : Prop where
  start : I .initial
  terminal : ∀ {g o}, I g → AutomaticOutcome g o → P o
  own : ∀ {g}, I g → Live g → g.current.turn = c →
    ∃ a, IsLegalAction g a ∧ Preserves I P g a
  opponent : ∀ {g a}, I g → g.current.turn ≠ c → IsLegalAction g a → Preserves I P g a

theorem Region.sound {c : Color} {P : Outcome → Prop} {I : Game → Prop}
    (h : Region c P I) : Forces c P := by
  classical
  have choices (g : Game) : ∃ a, (Live g → IsLegalAction g a) ∧
      (I g → Live g → g.current.turn = c → Preserves I P g a) := by
    by_cases live : Live g
    · by_cases act : I g ∧ g.current.turn = c
      · obtain ⟨a, hl, hp⟩ := h.own act.1 live act.2
        exact ⟨a, fun _ ↦ hl, fun _ _ _ ↦ hp⟩
      · obtain ⟨a, hl⟩ := live.hasAction
        exact ⟨a, fun _ ↦ hl, fun hi _ ht ↦ (act ⟨hi, ht⟩).elim⟩
    · exact ⟨.claimDraw, fun hl ↦ (live hl).elim, fun _ hl _ ↦ (live hl).elim⟩
  choose s hs hp using choices
  refine ⟨s, fun g _ _ ↦ hs g, ?_⟩
  intro w b hw hb he
  have step (g : Game) (hi : I g) (a : Action) (ha : selectedAction w b g = a)
      (hl : IsLegalAction g a) : Preserves I P g a := by
    by_cases turn : g.current.turn = c
    · have eq : selectedAction w b g = s g := by
        subst c
        exact (show selectedAction w b g = seat g.current.turn w b g by
          cases ht : g.current.turn <;> simp [seat, selectedAction, ht]).trans (congrFun he g)
      rw [← ha, eq]
      exact hp g hi hl.live turn
    · exact h.opponent hi turn hl
  obtain ⟨o, ho⟩ := result_exists hw hb .initial .initial
  refine ⟨o, ho, ?_⟩
  suffices safe : ∀ {g o}, ResultsIn w b g o → I g → P o from safe ho h.start
  intro g o res
  induction res with
  | automatic ht => exact fun hi ↦ h.terminal hi ht
  | claimDraw ha hl => exact fun hi ↦ step _ hi _ ha hl
  | play ha hl _ ih => exact fun hi ↦ ih (step _ hi _ ha hl)

end Chess
