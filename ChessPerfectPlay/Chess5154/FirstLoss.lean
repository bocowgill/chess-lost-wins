module

public import ChessPerfectPlay.Chess5154.Exchange

@[expose] public section

/-!
# A necessary exchange for any forced win from the root

A winning attack must admit a line with no captures or promotions up
to a contact against the battery. The attack must then win against
*every* legal defense, including a capture on the last mover's square.
One can conclude this without positing any winner at the root.
-/

namespace Chess

open Threat Cover Roster

namespace ExchangePlan

variable {d : Color} {I : Position → Prop} (plan : ExchangePlan d I)

/-- A real contact, including the unrestricted reply quantifier. -/
def Survives (d : Color) (I : Position → Prop) : Prop :=
  ∃ g a m, Exchange d I g a m ∧ Fresh d.other (g.play a) ∧
    ∀ b, IsLegalPly (g.play a).current b → Fresh d.other ((g.play a).play b)

include plan

private theorem advance {g : Game} (front : Front d I g)
    (attack : Fresh d.other g) : Survives d I := by
  obtain ⟨turn,clean,stage⟩ := front
  obtain ⟨a,ha,tree,clock,step⟩ := attack.tree.choose_attack attack.clock turn
  have legal : IsLegalAction g (.play a) := ⟨live_of_fresh attack ⟨_,ha⟩,ha⟩
  have h₁ := attack.extend tree clock step
  obtain ⟨pr,m,move,pm,alt⟩ := plan.reply turn stage (clean.full _) ha
  have own : (g.play a).current.turn = d := by
    change g.current.turn.other = d
    rw [turn,Color.other_other]
  have hm : IsLegalAction (g.play a) (.play m) :=
    ⟨live_of_fresh h₁ ⟨_,move⟩,move⟩
  have all (b) (hb : IsLegalPly (g.play a).current b) : Fresh d.other ((g.play a).play b) :=
    (h₁.reply (own.trans_ne (Ne.symm (apart _))) hb).1
  rcases alt with eq | ⟨unhurt,free,next⟩
  · exact ⟨_,_,_,⟨clean,stage,turn,legal,pr,hm,pm,eq⟩,h₁,all⟩
  have smaller : rank d.other ((g.play a).play m).current < rank d.other g.current :=
    (all m move).earlier _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact advance ⟨congrArg Color.other own,(clean.play legal unhurt pr).play hm free pm,next⟩
    (all m move)
termination_by rank d.other g.current
decreasing_by exact smaller

theorem necessary (win : Wins d.other) : Survives d I := by
  have init : Fresh d.other .initial :=
    ⟨(wins_iff _).mp win,Nat.zero_le _,fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  by_cases starts : initialPosition.turn = d
  · obtain ⟨m,move,free,pr,s⟩ := plan.startWhite starts
    have legal : IsLegalAction .initial (.play m) :=
      ⟨live_of_fresh init ⟨_,move⟩,move⟩
    exact plan.advance (g := Game.initial.play m)
      ⟨congrArg Color.other starts,.play .initial legal free pr,s⟩
      (init.reply (starts.trans_ne (Ne.symm (apart _))) move).1
  exact plan.advance ⟨(Color.other_of_ne (Ne.symm starts)).symm,.initial,
    plan.startBlack starts⟩ init

/-- Any legal non-losing reply to each exchange opportunity suffices.
It may be a different move from the exhibited recapture. -/
theorem escape (safe : ∀ {g a m}, Exchange d I g a m →
    ∃ b, IsLegalPly (g.play a).current b ∧ ¬Threat d.other ((g.play a).play b).current) :
    Avoids d := by
  have eq := avoids_iff d.other
  rw [Color.other_other] at eq
  apply eq.mpr
  intro attack
  obtain ⟨_,_,_,event,_,all⟩ := plan.necessary attack.wins
  obtain ⟨_,hl,h⟩ := safe event
  exact h (all _ hl).tree

end ExchangePlan

namespace Battery

/-- Either player can force the opponent to part with at least one
unit, possibly a pawn, as a condition of checkmating the defender. -/
theorem first_loss (d : Color) :
    ForcesEnd d fun t o ↦ o = .win d.other →
      AfterExchange d (Stage d) t ∧ count d.other t.current.board ≤ 15 := by
  obtain ⟨s,legal,run⟩ := (plan d).guarantee
  refine ⟨s,legal,fun w b hw hb h ↦ ?_⟩
  obtain ⟨t,o,game,prop⟩ := run w b hw hb h
  exact ⟨t,o,game,fun win ↦ ⟨prop win,(prop win).less⟩⟩

theorem opening_trade (d : Color) (win : Wins d.other) :
    ∃ g a m, Exchange d (Stage d) g a m ∧
      Reachable ((g.play a).play m) ∧ Fresh d.other ((g.play a).play m) ∧
      count d.other ((g.play a).play m).current.board = 15 ∧
      15 ≤ count d ((g.play a).play m).current.board ∧
      ((g.play a).play m).current.halfmoveClock = 0 := by
  obtain ⟨g,a,m,event,_,all⟩ := (plan d).necessary win
  obtain ⟨us,them⟩ := event.outnumbered
  refine ⟨_,_,_,event,event.reached,all m event.returnMove.2,us,?_,event.reset⟩
  rcases them with ⟨_,h⟩ | ⟨_,h⟩
  · exact h.ge
  · rw [h]
    decide

end Battery
end Chess
