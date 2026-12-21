module

public import ChessPerfectPlay.Chess5154.Tandem

@[expose] public section

/-!
# The first obstruction to continuing the paired play

A maximal trace has a genuine winner on both actual histories, with
the same winner at every earlier paired checkpoint. This statement
does not evaluate a game by restricting its legal moves to the trace.
-/

namespace Chess.Tandem

variable {c : Color} {g h : Game} {a b : Ply}

inductive Trace (c : Color) : Game → Game → Prop
  | start : Trace c .initial .initial
  | step {g h : Game} {a b : Ply} (before : Trace c g h) (ok : Continues c g h a b) :
      Trace c (next g a b) (next h b a)

def Blocked (c : Color) (g h : Game) := ∀ a b, ¬Continues c g h a b

theorem Trace.flip (w : Trace c g h) : Trace c h g := by
  induction w with
  | start => exact .start
  | step _ ok ih => exact .step ih ok.flip

theorem Trace.winning (w : Trace c g h) (win : Wins c) : Pair c g h := by
  induction w with
  | start => exact first win
  | step _ ok ih => exact ih.extend ok

theorem Blocked.flip (p : Blocked c g h) : Blocked c h g :=
  fun a b ok ↦ p b a ok.flip

theorem halt {g h : Game} (win : Wins c) (w : Trace c g h) :
    ∃ u v, Trace c u v ∧ Pair c u v ∧ Blocked c u v ∧ g.previous.length ≤ u.previous.length := by
  by_cases done : Blocked c g h
  · exact ⟨_,_,w,w.winning win,done,le_rfl⟩
  unfold Blocked at done
  push Not at done
  obtain ⟨m,n,ok⟩ := done
  have child := w.step ok
  have room := (child.winning win).left.budget
  change g.previous.length + 2 + _ ≤ _ at room
  obtain ⟨u,v,t,p,no,le⟩ := halt win child
  exact ⟨_,_,t,p,no,(Nat.le_add_right _ 2).trans le⟩
termination_by 19050 - g.previous.length
decreasing_by
  change 19050 - (g.previous.length + 2) < _
  omega

theorem noWhite (p : Blocked .white g h) (ha : Eligible g a) (hb : Eligible h b) :
    ¬SquarePair g h a b := fun moves ↦ p a b ⟨moves,ha,hb⟩

theorem if_white (win : Wins .white) :
    ∃ g h, Trace .white g h ∧ Pair .white g h ∧ 2 ≤ g.previous.length ∧
      (∃ a, Eligible g a) ∧ (∃ b, Eligible h b) ∧
      ∀ a b, Eligible g a → Eligible h b → ¬SquarePair g h a b := by
  obtain ⟨a,ha⟩ := (first win).attack
  have key := (Opening.first_iff a).mp ha.1
  have edge : Continues .white .initial .initial a a := ⟨opening key key,ha,ha⟩
  obtain ⟨g,h,path,p,stop,le⟩ := halt win (.step .start edge)
  exact ⟨g,h,path,p,le,p.attack,p.flip.attack,fun _ _ ↦ noWhite stop⟩

theorem Pair.child (p : Pair .black g h) (step : Order g a b) :
    Reachable (next g a b) := by
  have win := p.wins.reply (by rw [p.turn]; decide) step.1
  exact (p.left.play (ply := a) ⟨p.live,step.1⟩).play
    ⟨win.live (fun mate ↦ mate.2 ⟨_,step.2⟩),step.2⟩

def Conflict (g h : Game) : Prop :=
  ∃ a, IsLegalPly g.current a ∧ (∃ b, Answers g a b) ∧
    ∀ b, Answers g a b → ¬SquarePair g h a b

def Strict (g h : Game) (a b : Ply) : Prop :=
  SquarePair g h a b ∧ WinsFrom .black (next g a b) ∧ AvoidsFrom .white (next h b a)

theorem alternative (p : Pair .black g h) (stop : Blocked .black g h)
    (ok : ¬Conflict g h) (ha : IsLegalPly g.current a) :
    ∃ b, Strict g h a b := by
  have somePair : ∃ b, Answers g a b ∧ SquarePair g h a b := by
    by_contra! bad
    exact ok ⟨a,ha,p.respond ha,bad⟩
  obtain ⟨b,hb,moves⟩ := somePair
  refine ⟨b,moves,hb.2,(History.determined .black (p.flip.child moves.2.1)).mpr ?_⟩
  exact fun bad ↦ stop a b ⟨moves,hb,moves.2.1,bad⟩

theorem opening_no_conflict : ¬Conflict .initial .initial := by
  rintro ⟨a,ha,⟨b,hb⟩,no⟩
  have mem := (Opening.first_iff _).mp ha
  have reached := (Opening.reply_iff mem _).mp hb.1.2
  have first : b ∈ Opening.white := by simpa using Tempo.back reached
  exact no _ hb (opening mem first)

end Chess.Tandem
