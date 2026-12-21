module

public import ChessPerfectPlay.Chess5154.ExchangePlan

@[expose] public section

/-!
# What any winning opponent must concede

An exchange plan guarantees a response on the last mover's square before
suffering any unanswered loss. The opponent may invade an empty square.
In this case the first loss is wholly on the attacker's side.
-/

namespace Chess

open Cover Roster

/-- No captures or promotions anywhere in the history. -/
inductive Pristine : Game → Prop
  | initial : Pristine .initial
  | play {g m} (before : Pristine g) (legal : IsLegalAction g (.play m))
      (free : ¬IsCapture g.current m) (noPromotion : m.promotion = none) : Pristine (g.play m)

variable {g : Game} {d : Color} {a m : Ply} {I : Position → Prop}

theorem Pristine.reachable (h : Pristine g) : Reachable g := by
  induction h with
  | initial => exact .initial
  | play _ legal _ _ ih => exact ih.play legal

theorem Pristine.full (h : Pristine g) (c : Color) : count c g.current.board = 16 := by
  induction h with
  | initial => exact Roster.initial c
  | play _ legal free _ ih => exact (untouched c legal.2 free).trans ih

/-- The loss may be a recaptured attacker or an outright sacrifice. -/
structure Exchange (d : Color) (I : Position → Prop) (g : Game) (a m : Ply) : Prop where
  before : Pristine g
  position : I g.current
  attacker : g.current.turn = d.other
  advance : IsLegalAction g (.play a)
  ordinary : a.promotion = none
  returnMove : IsLegalAction (g.play a) (.play m)
  regular : m.promotion = none
  same : m.dst = a.dst

namespace Exchange

variable (h : Exchange d I g a m)
include h

theorem reply_turn : (g.play a).current.turn = d := by
  change g.current.turn.other = d
  rw [h.attacker,Color.other_other]

theorem taken : IsCapture (g.play a).current m := by
  obtain ⟨u,landed,_⟩ := Cover.landed h.advance.2.1
  change IsCapture (applyPly g.current a) m
  exact .inl (by change applyBoard g.current a m.dst ≠ none; rw [h.same,landed]; simp)

theorem reached : Reachable ((g.play a).play m) :=
  (h.before.reachable.play h.advance).play h.returnMove

theorem reset : ((g.play a).play m).current.halfmoveClock = 0 :=
  clock_zero (p := (g.play a).current) (m := m) (.inr h.taken)

theorem outnumbered : count d.other ((g.play a).play m).current.board = 15 ∧
    ((IsCapture g.current a ∧ count d ((g.play a).play m).current.board = 15) ∨
     (¬IsCapture g.current a ∧ count d ((g.play a).play m).current.board = 16)) := by
  have up : count d.other (g.play a).current.board = 16 := by
    have step := moving h.advance.2
    rw [h.attacker] at step
    exact step.trans (h.before.full _)
  have down : count d.other ((g.play a).play m).current.board + 1 = 16 := by
    have step := captured h.returnMove.2 h.taken
    rw [h.reply_turn] at step
    exact step.trans up
  refine ⟨Nat.succ.inj down,?_⟩
  have same := moving h.returnMove.2
  rw [h.reply_turn] at same
  by_cases hit : IsCapture g.current a
  · have step := (captured h.advance.2 hit).trans (h.before.full _)
    rw [h.attacker,Color.other_other] at step
    exact .inl ⟨hit,same.trans (Nat.succ.inj step)⟩
  exact .inr ⟨hit,same.trans ((untouched d h.advance.2 hit).trans (h.before.full _))⟩

end Exchange

/-- The exchange occurred on the actual history, with no restriction
on the later legal moves. -/
inductive AfterExchange (d : Color) (I : Position → Prop) : Game → Prop
  | here {g : Game} {a m : Ply} (event : Exchange d I g a m) : AfterExchange d I ((g.play a).play m)
  | later {g : Game} {m : Ply} (seen : AfterExchange d I g) (legal : IsLegalAction g (.play m)) :
      AfterExchange d I (g.play m)

theorem AfterExchange.less (seen : AfterExchange d I g) : count d.other g.current.board ≤ 15 := by
  induction seen with
  | here event => exact event.outnumbered.1.le
  | later _ legal ih => exact (nonincreasing _ legal.2).trans ih

namespace ExchangePlan

def Front (d : Color) (I : Position → Prop) (g : Game) : Prop :=
  g.current.turn = d.other ∧ Pristine g ∧ I g.current

/-- On the defender's turn it suffices that some legal response restores
the front or reaches an exchange. This prevents a terminal loss in between. -/
def Pending (d : Color) (I : Position → Prop) (g : Game) : Prop :=
  g.current.turn = d ∧ ∃ m, IsLegalPly g.current m ∧
    (Live g → Front d I (g.play m) ∨ AfterExchange d I (g.play m))

def Region (d : Color) (I : Position → Prop) (g : Game) : Prop :=
  Front d I g ∨ Pending d I g ∨ AfterExchange d I g

variable (plan : ExchangePlan d I)
include plan

theorem start : Region d I .initial := by
  by_cases ht : initialPosition.turn = d
  · obtain ⟨m,legal,free,pr,s⟩ := plan.startWhite ht
    exact .inr (.inl ⟨ht,m,legal,fun live ↦ .inl ⟨congrArg Color.other ht,
      .play .initial ⟨live,legal⟩ free pr,s⟩⟩)
  exact .inl ⟨(Color.other_of_ne (Ne.symm ht)).symm,.initial,plan.startBlack ht⟩

theorem wait (h : Front d I g) (ha : IsLegalAction g (.play a)) :
    Pending d I (g.play a) := by
  obtain ⟨ht,clean,stage⟩ := h
  obtain ⟨pr,m,leg,pm,next⟩ := plan.reply ht stage (clean.full d) ha.2
  have opp : (g.play a).current.turn = d := by
    change g.current.turn.other = d
    rw [ht,Color.other_other]
  refine ⟨opp,m,leg,fun live ↦ ?_⟩
  rcases next with same | ⟨aFree,mFree,s⟩
  · exact .inr (.here ⟨clean,stage,ht,ha,pr,⟨live,leg⟩,pm,same⟩)
  exact .inl ⟨congrArg Color.other opp,
    (clean.play ha aFree pr).play ⟨live,leg⟩ mFree pm,s⟩

theorem guarantee : ForcesEnd d fun t o ↦ o = .win d.other → AfterExchange d I t := by
  apply EndRegion.sound (I := Region d I)
  constructor
  · exact plan.start
  · intro g o h res win
    cases res with
    | checkmate mate =>
      rcases h with ⟨turn,_⟩ | ⟨_,m,leg,_⟩ | seen
      · rw [turn,Color.other_other] at win
        exact (apart d (Outcome.win.inj win).symm).elim
      · exact (mate.2 ⟨_,leg⟩).elim
      exact seen
    | _ => cases win
  · intro g h live turn
    rcases h with ⟨ht,_⟩ | ⟨_,m,legal,safe⟩ | seen
    · exact (apart d (ht.symm.trans turn)).elim
    · refine ⟨.play m,⟨live,legal⟩,?_⟩
      exact (safe live).imp_right Or.inr
    obtain ⟨m,hm⟩ := live.hasMove
    exact ⟨.play m,⟨live,hm⟩,Or.inr (.inr (seen.later ⟨live,hm⟩))⟩
  · intro g action h turn leg
    cases action with
    | claimDraw => exact fun h ↦ by cases h
    | play m =>
      rcases h with f | k | seen
      · exact Or.inr (.inl (plan.wait f leg))
      · exact (turn k.1).elim
      exact Or.inr (.inr (seen.later leg))

end ExchangePlan
end Chess
