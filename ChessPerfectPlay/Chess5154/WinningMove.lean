module

public import ChessPerfectPlay.Chess5154.Continuation
public import ChessPerfectPlay.Chess5154.Prefix

@[expose] public section

/-!
# Winning moves at any legal game history

All draw rules remain operative. For the opponent case change the
opposing strategy at one history only. No longer history can revisit
that same game object, even if the position repeats.
-/

namespace Chess

namespace ResultsIn

variable {w b u v : Strategy} {g h : Game} {o : Outcome}

theorem agree (play : ResultsIn w b h o)
    (agree : ∀ t : Game, h.previous.length ≤ t.previous.length →
      selectedAction w b t = selectedAction u v t) : ResultsIn u v h o := by
  induction play with
  | automatic ha => exact .automatic ha
  | @claimDraw g sel leg => exact .claimDraw ((agree g le_rfl).symm.trans sel) leg
  | @play g m _ sel leg _ ih =>
    exact .play ((agree g le_rfl).symm.trans sel) leg
      (ih fun t ht ↦ agree t (le_trans (Nat.le_succ _) ht))

theorem chosen {c : Color} (play : ResultsIn w b g (.win c)) (alive : Live g) :
    ∃ a, selectedAction w b g = .play a ∧ IsLegalPly g.current a := by
  cases play with
  | automatic ha => exact (alive ⟨_,ha⟩).elim
  | play sel leg _ => exact ⟨_,sel,leg.2⟩

end ResultsIn

namespace WinsFrom

variable {c : Color} {g : Game} {m : Ply}

theorem initial : WinsFrom c .initial ↔ Wins c := by
  constructor
  · rintro ⟨s,hs,win⟩
    exact ⟨s,hs,fun w b hw hb eq ↦ ⟨_,win w b hw hb eq,rfl⟩⟩
  rintro ⟨s,hs,win⟩
  refine ⟨s,hs,fun w b hw hb eq ↦ ?_⟩
  obtain ⟨o,res,rfl⟩ := win w b hw hb eq
  exact res

theorem some_play (win : WinsFrom c g) :
    ∃ w b, ResultsIn w b g (.win c) := by
  obtain ⟨s,hs,run⟩ := win
  cases c
  · exact ⟨_,_,run s fallback hs (fallback_legal _) rfl⟩
  exact ⟨_,_,run fallback s (fallback_legal _) hs rfl⟩

theorem terminal (win : WinsFrom c g) (dead : ¬Live g) :
    IsCheckmate g.current ∧ g.current.turn.other = c := by
  obtain ⟨w,b,res⟩ := win.some_play
  cases res with
  | automatic auto =>
    cases auto with
    | checkmate mate => exact ⟨mate,rfl⟩
  | play _ leg _ => exact (dead leg.live).elim

theorem live (win : WinsFrom c g) (ok : ¬IsCheckmate g.current) : Live g :=
  Classical.byContradiction fun e ↦ ok (win.terminal e).1

theorem choose (win : WinsFrom c g) (turn : g.current.turn = c) :
    ∃ m, IsLegalAction g (.play m) ∧ WinsFrom c (g.play m) := by
  have alive : Live g := by
    by_contra dead
    exact Cover.apart c ((show c.other = g.current.turn.other by rw [turn]).trans
      (win.terminal dead).2)
  obtain ⟨s,hs,run⟩ := win
  have pick : ∃ m, s g = .play m ∧ IsLegalPly g.current m := by
    cases c
    · simpa [selectedAction,turn] using (run s fallback hs (fallback_legal _) rfl).chosen alive
    simpa [selectedAction,turn] using (run fallback s (fallback_legal _) hs rfl).chosen alive
  obtain ⟨a,sel,leg⟩ := pick
  refine ⟨a,⟨alive,leg⟩,s,hs,fun w b hw hb eq ↦ ?_⟩
  apply Prefix.step (run w b hw hb eq) _ leg
  rw [←sel,←eq]
  cases c <;> simp [selectedAction,turn,seat]

noncomputable def change (s : Strategy) (g : Game) (a : Action) : Strategy := by
  classical
  exact fun h ↦ if h = g then a else s h

theorem legal_change {s : Strategy} {a : Action}
    (old : IsLegalStrategy c s) (leg : IsLegalAction g a) :
    IsLegalStrategy c (change s g a) := by
  classical
  intro h reach turn alive
  simp only [change]
  split
  · subst h; exact leg
  exact old _ reach turn alive

theorem reply (win : WinsFrom c g) (turn : g.current.turn ≠ c)
    (leg : IsLegalPly g.current m) : WinsFrom c (g.play m) := by
  classical
  have act : IsLegalAction g (.play m) := ⟨win.live (fun h ↦ h.2 ⟨m,leg⟩),leg⟩
  obtain ⟨s,hs,run⟩ := win
  refine ⟨s,hs,fun w b hw hb eq ↦ ?_⟩
  have longer (t : Game) (ht : (g.play m).previous.length ≤ t.previous.length) : t ≠ g := by
    change g.previous.length + 1 ≤ _ at ht
    rintro rfl
    omega
  cases c
  · have ht := (Color.other_of_ne (Ne.symm turn)).symm
    have first := run w (change b g (.play m)) hw (legal_change hb act) eq
    have branch := Prefix.step first (by simp [selectedAction,ht,change,Color.other]) leg
    exact branch.agree fun t h ↦ by simp [selectedAction,change,longer t h]
  have ht := (Color.other_of_ne (Ne.symm turn)).symm
  have first := run (change w g (.play m)) b (legal_change hw act) hb eq
  have branch := Prefix.step first (by simp [selectedAction,ht,change,Color.other]) leg
  exact branch.agree fun t h ↦ by simp [selectedAction,change,longer t h]

end WinsFrom
end Chess
