module

public import ChessPerfectPlay.Chess5154.Reduction

@[expose] public section

/-!
# Closed regions and conditional exits

The predicate describes a set of positions. The opponent has no restrictions.
A region may send play to independently established safe regions. The special
case with no exits gives a strategy guarantee for every history in the region.
-/

namespace Chess

/-- A non-loss guarantee starting from the actual history g. -/
def AvoidsFrom (d : Color) (g : Game) : Prop :=
  ∃ s, IsLegalStrategy d s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat d w b = s → ∃ o, ResultsIn w b g o ∧ o ≠ .win d.other

theorem avoidsFrom_initial (d : Color) : AvoidsFrom d .initial ↔ Avoids d := Iff.rfl

structure Sanctuary (d : Color) (I : Position → Prop) : Prop where
  safe : ∀ {p}, I p → p.turn = d → ¬IsCheckmate p
  stay : ∀ {p}, I p → p.turn = d → HasLegalPly p →
    ∃ m, IsLegalPly p m ∧ I (applyPly p m)
  closed : ∀ {p m}, I p → p.turn ≠ d → IsLegalPly p m → I (applyPly p m)

variable {d : Color} {I : Position → Prop} {p : Position}

/-- This proves impossibility of a reduced attack, without evaluating clocks. -/
theorem Sanctuary.denies (h : Sanctuary d I) (hi : I p) : ¬Threat d.other p := by
  intro attack
  induction attack with
  | mate ht hm =>
    have turn := congrArg Color.other (Color.other_of_ne ht)
    simp only [Color.other_other] at turn
    exact h.safe hi turn hm
  | attack ht _ hl _ ih =>
    exact ih (h.closed hi (by rw [ht]; cases d <;> decide) hl)
  | defend ht _ moves _ _ ih =>
    have turn := congrArg Color.other (Color.other_of_ne ht)
    simp only [Color.other_other] at turn
    obtain ⟨m,hl,next⟩ := h.stay hi turn moves
    exact ih m hl next

/-- Choose one total legal strategy that works simultaneously on all reachable
histories in the region. Automatic results and opposing claims retain their
original priority. The defending player need never claim. -/
theorem Sanctuary.uniform (h : Sanctuary d I) :
    ∃ s, IsLegalStrategy d s ∧ ∀ w b, seat d w b = s →
      ∀ {g o}, I g.current → ResultsIn w b g o → o ≠ .win d.other := by
  classical
  have choices (p : Position) : ∃ m, HasLegalPly p → IsLegalPly p m ∧
      (I p → p.turn = d → I (applyPly p m)) := by
    by_cases hm : HasLegalPly p
    · by_cases act : I p ∧ p.turn = d
      · obtain ⟨m,hl,hn⟩ := h.stay act.1 act.2 hm
        exact ⟨m, fun _ ↦ ⟨hl,fun _ _ ↦ hn⟩⟩
      obtain ⟨m,hl⟩ := hm
      exact ⟨m,fun _ ↦ ⟨hl,fun hp ht ↦ (act ⟨hp,ht⟩).elim⟩⟩
    exact ⟨⟨kingHome d,kingHome d,none⟩,fun e ↦ (hm e).elim⟩
  choose f hf using choices
  let s : Strategy := fun g ↦ .play (f g.current)
  refine ⟨s,fun g _ _ live ↦ ⟨live,(hf _ (Live.hasMove live)).1⟩,?_⟩
  intro w b eq g o hi res
  induction res with
  | @automatic g o ha =>
    cases ha with
    | checkmate mate =>
      intro ho
      have ht := congrArg Color.other (Outcome.win.inj ho)
      rw [Color.other_other,Color.other_other] at ht
      exact h.safe hi ht mate
    | _ => exact fun he ↦ by contradiction
  | claimDraw => exact fun he ↦ by contradiction
  | @play g o m chosen hl _ ih =>
    apply ih
    by_cases ht : g.current.turn = d
    · have es : selectedAction w b g = seat d w b g := by
        cases d <;> simp [selectedAction,seat,ht]
      rw [es,eq] at chosen
      have em : f g.current = m := Action.play.inj chosen
      rw [← em]
      exact (hf _ hl.live.hasMove).2 hi ht
    exact h.closed hi ht hl.2

theorem Sanctuary.guarantee {g : Game} (h : Sanctuary d I)
    (hi : I g.current) (hr : Reachable g) : AvoidsFrom d g := by
  obtain ⟨s,hs,hg⟩ := h.uniform
  refine ⟨s,hs,?_⟩
  intro w b hw hb eq
  obtain ⟨o,ho⟩ := result_exists hw hb g hr
  exact ⟨o,ho,hg _ _ eq hi ho⟩

/-- Composition needs no transposition bookkeeping when crossing into a
second safe region. The chosen response can depend on the current region. -/
theorem Sanctuary.union {J : Position → Prop} (left : Sanctuary d I)
    (right : Sanctuary d J) : Sanctuary d (fun p ↦ I p ∨ J p) := by
  constructor
  · rintro p (hi|hj) t
    · exact left.safe hi t
    · exact right.safe hj t
  · rintro p (hi|hj) t m
    · obtain ⟨a,h,x⟩ := left.stay hi t m
      exact ⟨a,h,.inl x⟩
    · obtain ⟨a,h,x⟩ := right.stay hj t m
      exact ⟨a,h,.inr x⟩
  · rintro p m (hi|hj) t a
    · exact .inl (left.closed hi t a)
    · exact .inr (right.closed hj t a)

end Chess
