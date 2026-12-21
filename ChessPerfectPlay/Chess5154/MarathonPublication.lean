module

public import ChessPerfectPlay.Chess5154.MarathonStatements

@[expose] public section

namespace Chess.Marathon

open Chess.Small Chess.Small.Wing Chess.Small.Wing.Run
open Small.Script

private theorem replay_eq (g : Game) (xs : List Ply) :
    Line.run g xs = replay g xs := by
  induction xs generalizing g with
  | nil => rfl
  | cons m ms ih =>
    rw [Line.run_cons, ih]
    rfl

private theorem base_eq : here = base := replay_eq .initial opening

private theorem plan_eq (d : Color) : attack d = Blind.put (attackMoves d) .stop := by
  cases d <;> rfl

private theorem fromPlan (xs : List Ply) (p : Position) (last : Ply)
    (ok : Script.run eight (Blind.put xs .stop) p last = true) : FixedMate p xs := by
  induction xs generalizing p last with
  | nil => contradiction
  | cons m ms ih =>
    simp only [Blind.put, Script.run, Bool.and_eq_true, eight.correct,
      Script.against, Exec.inCheck_iff,
      Bool.or_eq_true, List.all_eq_true, eight.complete, Exec.play_eq] at ok
    refine ⟨ok.1, ?_⟩
    by_cases act : HasLegalPly (applyPly p m)
    · exact .inr ⟨act, fun r h ↦ ih _ r (ok.2.2 r h)⟩
    · left
      refine ⟨?_, act⟩
      rcases ok.2.1 with hit | nonempty
      · exact hit
      · exfalso
        have nil : eight.list (applyPly p m) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun r h ↦ act ⟨_, (eight.complete ..).mp h⟩
        simp [nil] at nonempty

private theorem point_plan (g : Game) (h : Fire g) : StrategyPoint g := by
  refine ⟨h.2.1, fromPlan _ _ (capture g.current.turn) ?_⟩
  rw [←plan_eq]
  exact h.2.2

/-- The fixed opening is reachable, live, full-army and starts at clock two. -/
theorem starting_point : Reachable base ∧ Live base ∧ Full base ∧
    base.current.halfmoveClock = 2 := by
  rw [←base_eq]
  exact ⟨atStart.1,atStart.2,armies,time⟩

/-- Maximum legal full-army live length from this exact history. -/
theorem longest : IsGreatest (spanLengths (fun _ ↦ True)) 2247 := by
  simpa only [spanLengths, lengths, ←base_eq] using fullLength

/-- The same sharp maximum when the mover can force a win at every point. -/
theorem lost_wins : IsGreatest (spanLengths (fun g ↦ WinsFrom g.current.turn g)) 2247 := by
  have pred : Winning = (fun g ↦ WinsFrom g.current.turn g) := rfl
  rw [←pred, spanLengths, ←base_eq]
  exact blunders

/-- Attainment using one four-instruction plan per color throughout. -/
theorem fixed_plan : IsGreatest (spanLengths StrategyPoint) 2247 := by
  simpa only [spanLengths, lengths, ←base_eq] using sharp StrategyPoint point_plan

/-- After the extremal segment Black can claim a draw, give checkmate on
the 150th half-move, or trigger the automatic 75-move draw. -/
theorem end_choices : ∃ u, Chain StrategyPoint base 2247 u ∧
    u.current.turn = .black ∧ u.current.halfmoveClock = 149 ∧
    IsLegalAction u .claimDraw ∧ IsLegalAction u (.play mateMove) ∧
    IsLegalAction u (.play drawMove) ∧
    (u.play mateMove).current.halfmoveClock = 150 ∧
    (u.play drawMove).current.halfmoveClock = 150 ∧
    AutomaticOutcome (u.play mateMove) (.win .black) ∧
    AutomaticOutcome (u.play drawMove) .draw := by
  obtain ⟨u,path,eq,claim,f,d,ft,dt,mate,draw⟩ := ending
  refine ⟨u, ?_, ?_, ?_, claim, f, d, ft, dt, mate, draw⟩
  · rw [←base_eq]
    exact path.map (fun g h ↦ point_plan g h.test)
  · rw [eq]
    rfl
  · rw [eq]
    rfl

end Chess.Marathon
