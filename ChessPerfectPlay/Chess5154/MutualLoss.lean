module

public import ChessPerfectPlay.Chess5154.Sustain

@[expose] public section

/-!
# A mutual-loss boundary for the original game

Neither player can force mate while keeping either army intact against
the defense proved here. Any forced win gives an actual threshold crossing
with the clock at zero. The result says nothing about the value after
the boundary.
-/

namespace Chess.Battery

open Cover Roster Threat

variable {d : Color} {p : Position} {a : Ply}

theorem trade_step (turn : p.turn = d.other) (wait : PendingTrade d p)
    (hl : IsLegalPly p a) : Prepare (PendingTrade d) (Mutual d) (applyPly p a) := by
  have own : (applyPly p a).turn = d := by
    change p.turn.other = d
    rw [turn,Color.other_other]
  obtain ⟨full,stage⟩ := wait
  by_cases cap : IsCapture p a
  · have take := loss_step turn hl cap
    rw [Color.other_other,full] at take
    have loss : count d (applyPly p a).board = 15 := Nat.succ.inj take
    rcases stage with ⟨intact,entry⟩ | ⟨depleted,_⟩
    · obtain ⟨_,m,leg,_,alt⟩ := (plan d).reply turn entry full hl
      have eq := alt.resolve_right fun h ↦ h.1 cap
      obtain ⟨v,on,_⟩ := landed hl.1
      have caught : IsCapture (applyPly p a) m :=
        .inl (by change applyBoard p a m.dst ≠ none; rw [eq,on]; simp)
      have debit := (loss_step own leg caught).trans ((unit_step turn hl).trans intact)
      exact .inr ⟨_,leg,.inl ⟨(unit_step own leg).trans loss,(Nat.succ.inj debit).le,
        clock_zero (.inr caught)⟩⟩
    exact .inl ⟨loss,(unit_step turn hl).le.trans depleted,clock_zero (.inr cap)⟩
  rcases stage with ⟨intact,entry⟩ | ⟨depleted,i,h⟩
  · obtain ⟨_,leg,next⟩ := sustain turn full intact entry hl cap
    exact .inr ⟨_,leg,.inr next⟩
  have miss : ¬(recovery d).exit i a.dst := fun gate ↦ by
    obtain ⟨_,_,on⟩ := ((recovery d).hit h hl gate).1
    exact cap (.inl (by rw [on]; simp))
  obtain ⟨m,leg,active⟩ := (recovery d).respond turn h hl miss
  have remain := (unit_step own leg).trans ((untouched d hl cap).trans full)
  have low := (nonincreasing d.other leg).trans ((unit_step turn hl).le.trans depleted)
  exact .inr ⟨m,leg,.inr ⟨remain,.inr ⟨low,active⟩⟩⟩

theorem both_plan (d : Color) : CutPlan d (PendingTrade d) (Mutual d) := by
  constructor
  · intro turn
    obtain ⟨m,leg,safe,_,stage⟩ := (plan d).startWhite turn
    exact .inr ⟨_,leg,.inr ⟨(untouched _ leg safe).trans (initial _),
      .inl ⟨(untouched _ leg safe).trans (initial _),stage⟩⟩⟩
  · intro turn
    exact ⟨initial _,.inl ⟨initial _,(plan d).startBlack turn⟩⟩
  · exact trade_step

theorem crossed {g : Game} (past : Passed (Mutual d) g) :
    count d g.current.board ≤ 15 ∧ count d.other g.current.board ≤ 15 := by
  induction past with
  | now h => exact ⟨h.1.le,h.2.1⟩
  | later _ legal ih =>
    exact ⟨(nonincreasing _ legal.2).trans ih.1,(nonincreasing _ legal.2).trans ih.2⟩

/-- One strategy for each seat, universally quantified over opponents. -/
theorem both_losses (d : Color) :
    ForcesEnd d fun t o ↦ o = .win d.other →
      Passed (Mutual d) t ∧ count d t.current.board ≤ 15 ∧
        count d.other t.current.board ≤ 15 := by
  obtain ⟨s,leg,play⟩ := (both_plan d).force
  refine ⟨s,leg,fun w b hw hb h ↦ ?_⟩
  obtain ⟨t,o,path,exit⟩ := play w b hw hb h
  exact ⟨_,_,path,fun win ↦ ⟨exit win,crossed (exit win)⟩⟩

theorem boundary (d : Color) (win : Wins d.other) :
    ∃ g, Reachable g ∧ count d g.current.board = 15 ∧
      count d.other g.current.board ≤ 15 ∧ g.current.halfmoveClock = 0 ∧
      Fresh d.other g := by
  obtain ⟨g,reach,hit,fresh⟩ := (both_plan d).necessary win
  exact ⟨g,reach,hit.1,hit.2.1,hit.2.2,fresh⟩

end Chess.Battery
