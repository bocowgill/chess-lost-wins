module

public import ChessPerfectPlay.Chess5154.FirstLoss

@[expose] public section

/-!
# Stopping a forced attack at a structural boundary

A cut is specified at the start and the end of a defender's turn.
It can be reached upon the attacker's landing or on the defender's
reply. Both cases are needed for a capture that may be mate.
-/

namespace Chess

open Threat Cover

def Prepare (I T : Position → Prop) (p : Position) : Prop :=
  T p ∨ ∃ m, IsLegalPly p m ∧ (T (applyPly p m) ∨ I (applyPly p m))

structure CutPlan (d : Color) (I T : Position → Prop) : Prop where
  first : initialPosition.turn = d → Prepare I T initialPosition
  second : initialPosition.turn ≠ d → I initialPosition
  cross : ∀ {p : Position} {a : Ply}, p.turn = d.other → I p → IsLegalPly p a →
    Prepare I T (applyPly p a)

/-- The boundary appears on this actual legal history. -/
inductive Passed (T : Position → Prop) : Game → Prop
  | now {g} (gate : T g.current) : Passed T g
  | later {g m} (before : Passed T g) (legal : IsLegalAction g (.play m)) : Passed T (g.play m)

namespace CutPlan

variable {d : Color} {I T : Position → Prop} (plan : CutPlan d I T)

def Watching (d : Color) (I T : Position → Prop) (g : Game) : Prop :=
  (g.current.turn = d.other ∧ I g.current) ∨
  (g.current.turn = d ∧ Prepare I T g.current) ∨ Passed T g

def Hit (d : Color) (T : Position → Prop) : Prop :=
  ∃ g, Reachable g ∧ T g.current ∧ Fresh d.other g

include plan

theorem force : ForcesEnd d fun t o ↦ o = .win d.other → Passed T t := by
  apply EndRegion.sound (I := Watching d I T)
  constructor
  · by_cases h : initialPosition.turn = d
    · exact .inr (.inl ⟨h,plan.first h⟩)
    exact .inl ⟨(Color.other_of_ne (Ne.symm h)).symm,plan.second h⟩
  · intro g o h res win
    cases res with
    | checkmate mate =>
      rcases h with ⟨turn,_⟩ | ⟨_,gate | ⟨m,hl,_⟩⟩ | done
      · rw [turn,Color.other_other] at win
        exact (apart d (Outcome.win.inj win).symm).elim
      · exact .now gate
      · exact (mate.2 ⟨_,hl⟩).elim
      exact done
    | _ => cases win
  · intro g h live turn
    have past (done : Passed T g) :
        ∃ a, IsLegalAction g a ∧
          Keeps (Watching d I T) (fun t o ↦ o = .win d.other → Passed T t) g a := by
      obtain ⟨m,legal⟩ := live.hasMove
      exact ⟨.play m,⟨live,legal⟩,Or.inr (.inr (done.later ⟨live,legal⟩))⟩
    rcases h with ⟨opp,_⟩ | ⟨_,gate | ⟨m,legal,next⟩⟩ | done
    · exact (apart d (opp.symm.trans turn)).elim
    · exact past (.now gate)
    · refine ⟨.play m,⟨live,legal⟩,?_⟩
      rcases next with hit | safe
      · exact Or.inr (.inr (Passed.now hit))
      exact Or.inl ⟨congrArg Color.other turn,safe⟩
    exact past done
  · intro g a h turn hl
    cases a with
    | claimDraw => exact fun h ↦ by cases h
    | play m =>
      rcases h with ⟨opp,s⟩ | ⟨ours,_⟩ | done
      · have eq : (g.play m).current.turn = d := by
          change g.current.turn.other = d
          rw [opp,Color.other_other]
        exact Or.inr (.inl ⟨eq,plan.cross opp s hl.2⟩)
      · exact (turn ours).elim
      exact Or.inr (.inr (done.later hl))

private theorem seek {g : Game} (reach : Reachable g) (h : Fresh d.other g)
    (stage : g.current.turn = d.other ∧ I g.current ∨
     g.current.turn = d ∧ Prepare I T g.current) : Hit d T := by
  rcases stage with ⟨opp,i⟩ | ⟨us,wait⟩
  · obtain ⟨a,legal,tree,clock,step⟩ := h.tree.choose_attack h.clock opp
    have move : IsLegalAction g (.play a) := ⟨live_of_fresh h ⟨_,legal⟩,legal⟩
    have turn : (g.play a).current.turn = d := by
      change g.current.turn.other = d
      rw [opp,Color.other_other]
    exact seek (.play reach move) (h.extend tree clock step)
      (.inr ⟨turn,plan.cross opp i legal⟩)
  rcases wait with gate | ⟨m,legal,next⟩
  · exact ⟨_,reach,gate,h⟩
  have hl : IsLegalAction g (.play m) := ⟨live_of_fresh h ⟨_,legal⟩,legal⟩
  have fresh := (h.reply (us.trans_ne (Ne.symm (apart _))) legal).1
  rcases next with gate | i
  · exact ⟨_,reach.play hl,gate,fresh⟩
  have smaller := fresh.earlier _ List.mem_cons_self
  exact seek (reach.play hl) fresh (.inl ⟨congrArg Color.other us,i⟩)
termination_by rank d.other g.current
decreasing_by
  · exact step
  · exact smaller

theorem necessary (win : Wins d.other) : Hit d T := by
  have h : Fresh d.other .initial :=
    ⟨(wins_iff _).mp win,Nat.zero_le _,fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  apply plan.seek .initial h
  by_cases turn : initialPosition.turn = d
  · exact .inr ⟨turn,plan.first turn⟩
  exact .inl ⟨(Color.other_of_ne (Ne.symm turn)).symm,plan.second turn⟩

theorem sufficient (escape : ∀ u, Reachable u → T u.current → ¬Threat d.other u.current) :
    Avoids d := by
  have eq := avoids_iff d.other
  rw [Color.other_other] at eq
  apply eq.mpr
  intro tree
  obtain ⟨g,reach,gate,fresh⟩ := plan.necessary tree.wins
  exact escape g reach gate fresh.tree

end CutPlan
end Chess
