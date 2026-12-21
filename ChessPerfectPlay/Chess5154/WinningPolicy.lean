module

public import ChessPerfectPlay.Chess5154.Choice

@[expose] public section

/-!
# From optimal actions to a uniform winning policy

Use one strategy from either side of every reachable game, including
ones inconsistent with its own earlier advice. No requirement to save
draws is made here. Only the preservation of wins is at stake.
-/

namespace Chess.History

def WinningPolicy (s : Strategy) : Prop :=
  (∀ c, IsLegalStrategy c s) ∧
  ∀ (c : Color) (g : Game), Reachable g → WinsFrom c g →
    ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
      seat c w b = s → ResultsIn w b g (.win c)

def SameView (n : ℕ) (g h : Game) : Prop :=
  g.current = h.current ∧ g.previous.take n = h.previous.take n

def UsesWindow (n : ℕ) (s : Strategy) : Prop :=
  ∀ g h, SameView n g h → s g = s h

def Opportunity (g : Game) : Prop :=
  Reachable g ∧ Live g ∧ WinsFrom g.current.turn g

def Good (g : Game) (m : Ply) : Prop :=
  IsLegalPly g.current m ∧ WinsFrom g.current.turn (g.play m)

variable {s w b : Strategy} {g h : Game} {n k : ℕ}

theorem SameView.refl (n : ℕ) (g : Game) : SameView n g g := ⟨rfl,rfl⟩

theorem SameView.symm (e : SameView n g h) : SameView n h g :=
  ⟨e.1.symm,e.2.symm⟩

theorem SameView.mono (e : SameView n g h) (le : k ≤ n) : SameView k g h := by
  refine ⟨e.1,?_⟩
  simpa [List.take_take,min_eq_left le] using congrArg (List.take k) e.2

theorem SameView.play (e : SameView n g h) (a : Ply) :
    SameView (n+1) (g.play a) (h.play a) := by
  simp only [SameView,Game.play,List.take_succ_cons,e.1,e.2,and_self]

theorem selected_eq {c : Color} (turn : g.current.turn = c) (eq : seat c w b = s) :
    selectedAction w b g = s g := by cases c <;> simp [selectedAction,turn,←eq,seat]

theorem Opportunity.move (hi : Opportunity g) : ∃ m, Good g m :=
  (forced hi.1 rfl hi.2.1).mp hi.2.2

theorem WinningPolicy.choice (policy : WinningPolicy s) (hi : Opportunity g) :
    ∃ a, s g = .play a ∧ Good g a := by
  have atSeat := policy.2 _ _ hi.1 hi.2.2
  obtain ⟨a,eq,hl⟩ := (atSeat s s (policy.1 _) (policy.1 _) (by
    cases g.current.turn <;> rfl)).chosen hi.2.1
  have chosen : s g = .play a := by
    cases h : g.current.turn <;> simpa [selectedAction,h] using eq
  refine ⟨a,chosen,hl,s,policy.1 _,fun w b hw hb side ↦ ?_⟩
  exact Prefix.step (atSeat w b hw hb side) ((selected_eq rfl side).trans chosen) hl

theorem policy_of_choices (legal : ∀ c, IsLegalStrategy c s)
    (picks : ∀ g, Opportunity g → ∃ a, s g = .play a ∧ Good g a) : WinningPolicy s := by
  refine ⟨legal,?_⟩
  intro c start reach win w b hw hb seat
  obtain ⟨o,res⟩ := result_exists hw hb start reach
  suffices eq : ∀ {g o}, ResultsIn w b g o → Reachable g → WinsFrom c g → o = .win c by
    exact eq res reach win ▸ res
  intro g o result
  induction result with
  | @automatic g o terminal =>
    intro _ yes
    obtain ⟨u,v,res⟩ := yes.some_play
    exact (ResultsIn.automatic terminal).unique res
  | @claimDraw g eq hl =>
    intro rg yes
    by_cases turn : g.current.turn = c
    · subst c
      obtain ⟨m,choice,_⟩ := picks g ⟨rg,hl.live,yes⟩
      cases ((selected_eq rfl seat).symm.trans eq).symm.trans choice
    exact (yes.no_claim rg turn hl.live hl.2).elim
  | @play g m _ eq hl _ ih =>
    intro rg yes
    apply ih (rg.play hl)
    by_cases turn : g.current.turn = c
    · subst c
      obtain ⟨a,choice,_,child⟩ := picks g ⟨rg,hl.live,yes⟩
      cases Action.play.inj (eq.symm.trans ((selected_eq rfl seat).trans choice))
      exact child
    exact yes.reply turn hl.2

def CommonMoves (n : ℕ) : Prop :=
  ∀ g, Opportunity g → ∃ a, ∀ h, Opportunity h → SameView n g h → Good h a

theorem policy_of_common (common : CommonMoves n) : ∃ s, UsesWindow n s ∧ WinningPolicy s := by
  classical
  have select : ∀ (p : Position) (past : List Position), ∃ a : Action,
      (HasLegalPly p → ∃ m, a = .play m ∧ IsLegalPly p m) ∧
      ∀ g : Game, Opportunity g → g.current = p → g.previous.take n = past →
        ∃ m, a = .play m ∧ Good g m := by
    intro p past
    by_cases ex : ∃ g : Game, Opportunity g ∧ g.current = p ∧ g.previous.take n = past
    · obtain ⟨g,hg,rfl,rfl⟩ := ex
      obtain ⟨a,spec⟩ := common g hg
      exact ⟨.play a,fun _ ↦ ⟨a,rfl,(spec g hg (.refl ..)).1⟩,fun h hh eq tail ↦
        ⟨a,rfl,spec h hh ⟨eq.symm,tail.symm⟩⟩⟩
    by_cases move : HasLegalPly p
    · obtain ⟨m,hm⟩ := move
      exact ⟨.play m,fun _ ↦ ⟨m,rfl,hm⟩,fun g hi eq t ↦ (ex ⟨g,hi,eq,t⟩).elim⟩
    exact ⟨.claimDraw,fun yes ↦ (move yes).elim,fun g hi eq t ↦ (ex ⟨g,hi,eq,t⟩).elim⟩
  choose act hl hp using select
  refine ⟨fun g ↦ act g.current (g.previous.take n),fun g h view ↦ ?_,policy_of_choices ?_ ?_⟩
  · simp only [view.1,view.2]
  · intro c g _ _ live
    obtain ⟨m,eq,leg⟩ := hl _ (g.previous.take n) (Live.hasMove live)
    simp only [eq]
    exact ⟨live,leg⟩
  exact fun g hi ↦ hp _ _ g hi rfl rfl

end Chess.History
