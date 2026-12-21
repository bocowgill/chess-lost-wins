module

public import ChessPerfectPlay.Chess5154.Race

@[expose] public section

/-!
# Local invariant certificates at arbitrary reachable histories

Family members may reuse a strategy even when their pasts differ.
The starting history is a parameter, including in the payoff.
-/

namespace Chess.History

def ForcesFrom (c : Color) (P : Outcome → Prop) (g : Game) : Prop :=
  ∃ s, IsLegalStrategy c s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat c w b = s → ∃ o, ResultsIn w b g o ∧ P o

structure Zone (c : Color) (P : Outcome → Prop) (I : Game → Prop) : Prop where
  terminal : ∀ {g o}, I g → AutomaticOutcome g o → P o
  own : ∀ {g}, I g → Live g → g.current.turn = c →
    ∃ a, IsLegalAction g a ∧ Preserves I P g a
  opponent : ∀ {g a}, I g → g.current.turn ≠ c → IsLegalAction g a → Preserves I P g a

theorem Zone.sound {c : Color} {P : Outcome → Prop} {I : Game → Prop}
    (h : Zone c P I) {start : Game} (reach : Reachable start) (inside : I start) :
    ForcesFrom c P start := by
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
  obtain ⟨o, ho⟩ := result_exists hw hb start reach
  refine ⟨o, ho, ?_⟩
  suffices safe : ∀ {g o}, ResultsIn w b g o → I g → P o from safe ho inside
  intro g o res
  induction res with
  | automatic ht => exact fun hi ↦ h.terminal hi ht
  | claimDraw ha hl => exact fun hi ↦ step _ hi _ ha hl
  | play ha hl _ ih => exact fun hi ↦ ih (step _ hi _ ha hl)

theorem Zone.wins {c : Color} {I : Game → Prop} {g : Game}
    (h : Zone c (fun o ↦ o = .win c) I) (reach : Reachable g) (inside : I g) :
    WinsFrom c g := by
  obtain ⟨s,hs,take⟩ := h.sound reach inside
  refine ⟨s,hs,?_⟩
  intro w b hw hb seat
  obtain ⟨o,play,eq⟩ := take w b hw hb seat
  exact eq ▸ play

end Chess.History
