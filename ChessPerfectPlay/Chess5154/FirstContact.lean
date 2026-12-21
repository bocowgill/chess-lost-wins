module

public import ChessPerfectPlay.Chess5154.Patrol

@[expose] public section

/-!
# A necessary condition for any forced win

Follow a rank-decreasing attack against the patrol, retaining actual reachable
histories. The first unresolved move is a genuine capture with a fresh clock,
and a forced attack must survive it. No bound on the opening length is supplied.
-/

namespace Chess.Cover

open Threat

theorem live_of_fresh {g : Game} {a : Color} (h : Fresh a g) (moves : HasLegalPly g.current) :
    Live g := by
  rintro ⟨o,ha⟩
  have eq := h.automatic ha
  cases ha with
  | checkmate mate => exact mate.2 moves
  | _ => contradiction

namespace Patrol

variable {d : Color} {S : Type} (F : Patrol d S)

/-- Entry from either seat. White can enter immediately. Black must be able
to enter against every possible White first move. -/
structure Launch : Prop where
  first : initialPosition.turn = d → F.CanStart initialPosition
  second : initialPosition.turn ≠ d → ∀ m, IsLegalPly initialPosition m →
    F.CanStart (applyPly initialPosition m)

/-- The two clauses distinguish a first turn of White and a first turn of
Black. Subsequent transitions exclude all earlier hits on the watched set. -/
inductive Trace : Game → S → Prop
  | first {m i} (dStarts : initialPosition.turn = d) (legal : IsLegalAction .initial (.play m))
      (ready : ReadyAt d (F.mask i) (applyPly initialPosition m)) :
      Trace (Game.initial.play m) i
  | second {a m i} (dWaits : initialPosition.turn ≠ d)
      (opp : IsLegalAction .initial (.play a))
      (legal : IsLegalAction (Game.initial.play a) (.play m))
      (ready : ReadyAt d (F.mask i) (applyPly (applyPly initialPosition a) m)) :
      Trace ((Game.initial.play a).play m) i
  | cycle {g i a m j} (prior : Trace g i) (opp : IsLegalAction g (.play a))
      (miss : ¬F.exit i a.dst) (legal : IsLegalAction (g.play a) (.play m))
      (ready : ReadyAt d (F.mask j) ((g.play a).play m).current) :
      Trace ((g.play a).play m) j

structure Contact (g : Game) (i : S) (m : Ply) : Prop where
  trace : F.Trace g i
  reachable : Reachable g
  attacker : g.current.turn = d.other
  watched : ReadyAt d (F.mask i) g.current
  legal : IsLegalAction g (.play m)
  boundary : F.exit i m.dst
  captured : ∃ k, k ≠ .king ∧ g.current.board m.dst = some ⟨d,k⟩
  reset : (g.play m).current.halfmoveClock = 0
  smaller : Progress.material (g.play m).current.board < Progress.material g.current.board

private theorem meet_gate {g : Game} {i : S} (trace : F.Trace g i)
    (reachable : Reachable g) (turn : g.current.turn = d.other)
    (state : ReadyAt d (F.mask i) g.current) (force : Fresh d.other g) :
    ∃ u j m, F.Contact u j m ∧ Fresh d.other (u.play m) := by
  obtain ⟨a,ha,tree,clock,step⟩ := force.tree.choose_attack force.clock turn
  have hl : IsLegalAction g (.play a) := ⟨live_of_fresh force ⟨_,ha⟩,ha⟩
  have after := force.extend tree clock step
  by_cases contact : F.exit i a.dst
  · obtain ⟨target,reset,less⟩ := F.hit state ha contact
    exact ⟨g,i,a,⟨trace,reachable,turn,state,hl,contact,target,reset,less⟩,after⟩
  obtain ⟨m,hm,j,hn⟩ := F.respond turn state ha contact
  have ht : (g.play a).current.turn = d := by
    change g.current.turn.other = d
    rw [turn,Color.other_other]
  have legal : IsLegalAction (g.play a) (.play m) :=
    ⟨live_of_fresh after ⟨_,hm⟩,hm⟩
  have next := (after.reply (by rw [ht]; exact Ne.symm (apart _)) hm).1
  have decrease : rank d.other ((g.play a).play m).current < rank d.other g.current :=
    next.earlier _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact meet_gate (.cycle trace hl contact legal hn) (.play (.play reachable hl) legal)
    (congrArg Color.other ht) hn next
termination_by rank d.other g.current
decreasing_by exact decrease

theorem necessary (launch : F.Launch) (win : Wins d.other) :
    ∃ g i m, F.Contact g i m ∧ Fresh d.other (g.play m) := by
  have init : Fresh d.other .initial :=
    ⟨(wins_iff _).mp win, Nat.zero_le _, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  by_cases starts : initialPosition.turn = d
  · obtain ⟨m,hm,i,state⟩ := launch.first starts
    have legal : IsLegalAction .initial (.play m) := ⟨live_of_fresh init ⟨_,hm⟩,hm⟩
    have ne : Game.initial.current.turn ≠ d.other := starts.trans_ne (Ne.symm (apart _))
    exact F.meet_gate (.first starts legal state) (.play .initial legal)
      (congrArg Color.other starts) state (init.reply ne hm).1
  · have turn : Game.initial.current.turn = d.other := (Color.other_of_ne (Ne.symm starts)).symm
    obtain ⟨a,ha,tree,clock,step⟩ := init.tree.choose_attack init.clock turn
    have hl : IsLegalAction .initial (.play a) := ⟨live_of_fresh init ⟨_,ha⟩,ha⟩
    have after := init.extend tree clock step
    obtain ⟨m,hm,i,state⟩ := launch.second starts a ha
    have ht : (Game.initial.play a).current.turn = d := Color.other_of_ne starts
    have leg : IsLegalAction (Game.initial.play a) (.play m) :=
      ⟨live_of_fresh after ⟨_,hm⟩,hm⟩
    exact F.meet_gate (.second starts hl leg state) (.play (.play .initial hl) leg)
      (congrArg Color.other ht) state (after.reply (ht.trans_ne (Ne.symm (apart _))) hm).1

theorem sufficient (launch : F.Launch)
    (exits : ∀ g i m, F.Contact g i m → ¬Threat d.other (g.play m).current) :
    Avoids d := by
  have eq := avoids_iff d.other
  rw [Color.other_other] at eq
  apply eq.mpr
  intro threat
  obtain ⟨g,i,m,contact,next⟩ := F.necessary launch (threat.wins)
  exact exits _ _ _ contact next.tree

end Patrol
end Chess.Cover
