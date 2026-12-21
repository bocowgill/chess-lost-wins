module

public import ChessPerfectPlay.Chess5154.Tandem

@[expose] public section

/-!
# Copying the second player's replies along a row of real games

A response cycle at one time is useful. Its successive edges supply
the inputs at the next time. No fixed point of the response map,
or agreement on clockwise versus counterclockwise play, is needed.

Use a nonempty class closed under at least one successor, rather than
fixing a bound on the length of a ring. The maximal time will have
no such closed class on the moves, even when the input is restricted
to an arbitrary nonempty collection.
-/

namespace Chess.Relay

open Mirror Tandem

structure Filter where
  input : Game → Ply → Prop
  reply : Game → Ply → Ply → Prop

def Input (F : Filter) (g : Game) (a : Ply) := IsLegalPly g.current a ∧ F.input g a

def Ready (F : Filter) (g : Game) := ∃ a, Input F g a

/-- The third argument is the Black move expressed in White coordinates. -/
structure Pass (F : Filter) (g : Game) (a b : Ply) : Prop where
  input : Input F g a
  won : Answers g a b
  allowed : F.reply g a b
  ready : Ready F (next g a b)

/-- At each round the actual Black reply on the left supplies the
actual White move on the right. No outside equality of boards,
clocks, draw claims, or opponent moves is imposed. -/
inductive Edge (F : Filter) : ℕ → Game → Game → Prop
  | start (won : Wins .black) (available : Ready F .initial) : Edge F 0 .initial .initial
  | step {n g h a b c} (prev : Edge F n g h) (left : Pass F g a b) (right : Pass F h b c) :
      Edge F (n+1) (next g a b) (next h b c)

structure BoardAt (F : Filter) (n : ℕ) (g : Game) : Prop where
  reach : Reachable g
  player : g.current.turn = .white
  count : g.previous.length = 2*n
  won : WinsFrom .black g
  ready : Ready F g

variable {F : Filter} {n : ℕ} {g h : Game} {a b : Ply}

theorem BoardAt.advance (atG : BoardAt F n g) (step : Pass F g a b) :
    BoardAt F (n+1) (next g a b) := by
  have live := atG.won.live fun mate ↦ mate.2 ⟨_,step.input.1⟩
  have mid := atG.won.reply (by rw [atG.player]; decide) step.input.1
  have alive := mid.live fun mate ↦ mate.2 ⟨_,step.won.1.2⟩
  refine ⟨(atG.reach.play ⟨live,step.input.1⟩).play ⟨alive,step.won.1.2⟩,
    (Color.other_other _).trans atG.player,?_,step.won.2,step.ready⟩
  change g.previous.length+1+1 = _
  rw [atG.count]
  omega

theorem Edge.positions (e : Edge F n g h) : BoardAt F n g ∧ BoardAt F n h := by
  induction e with
  | start won avail =>
    have s : BoardAt F 0 .initial := ⟨.initial,rfl,rfl,WinsFrom.initial.mpr won,avail⟩
    exact ⟨s,s⟩
  | step _ left right ih => exact ⟨ih.1.advance left,ih.2.advance right⟩

/-- The row can be continued indefinitely in the spatial direction,
at one common finite time. The row need not be injective. -/
def Row (F : Filter) (n : ℕ) : Prop :=
  ∃ S : Game → Prop, (∃ g, S g) ∧ ∀ g, S g → ∃ h, S h ∧ Edge F n g h

/-- A terminal layer. In *every* nonempty collection of pending
first moves some move has no transferable winning reply in that collection. -/
def Cut (F : Filter) (n : ℕ) : Prop :=
  ∀ Y : Game → Ply → Prop, (∃ g a, Y g a) →
    ∃ g a, Y g a ∧ ∀ h b, Edge F n g h → Pass F g a b → ¬Y h b

theorem lift (Y : Game → Ply → Prop) (someY : ∃ g a, Y g a)
    (step : ∀ g a, Y g a → ∃ h b, Edge F n g h ∧ Pass F g a b ∧ Y h b) :
    Row F (n+1) := by
  let S (r : Game) := ∃ g h a b, r = next g a b ∧ Y g a ∧
    Edge F n g h ∧ Pass F g a b ∧ Y h b
  refine ⟨S,?_,?_⟩
  · obtain ⟨g,a,ha⟩ := someY
    obtain ⟨h,b,e,play,hb⟩ := step g a ha
    exact ⟨_,g,h,a,b,rfl,ha,e,play,hb⟩
  rintro _ ⟨g,h,a,b,rfl,_,edge,left,hb⟩
  obtain ⟨j,c,e,right,hc⟩ := step h b hb
  exact ⟨_,⟨h,j,b,c,rfl,hb,e,right,hc⟩,edge.step left right⟩

theorem closed (stop : ¬Row F (n+1)) : Cut F n := by
  intro Y someY
  by_contra fail
  apply stop
  apply lift Y someY
  push Not at fail
  exact fail

theorem limit (r : Row F n) : n ≤ 9525 := by
  obtain ⟨_,⟨g,hg⟩,more⟩ := r
  obtain ⟨_,_,e⟩ := more g hg
  have b := e.positions.1.reach.budget
  rw [e.positions.1.count] at b
  omega

theorem last (won : Wins .black) (first : Ready F .initial) :
    ∃ n, Row F n ∧ Cut F n := by
  classical
  have start : Row F 0 :=
    ⟨fun g ↦ g = Game.initial,⟨_,rfl⟩,fun _ h ↦ by
      subst h
      exact ⟨_,rfl,.start won first⟩⟩
  let n := Nat.findGreatest (Row F) 9525
  have top : Row F n := Nat.findGreatest_spec (Nat.zero_le _) start
  refine ⟨n,top,closed fun more ↦ ?_⟩
  have bad : n+1 ≤ n := Nat.le_findGreatest (limit more) more
  omega

def OnRow (F : Filter) (n : ℕ) (g : Game) : Prop :=
  ∃ S : Game → Prop, S g ∧ ∀ i, S i → ∃ j, S j ∧ Edge F n i j

theorem OnRow.more (s : OnRow F n g) : ∃ h, OnRow F n h ∧ Edge F n g h := by
  obtain ⟨S,start,go⟩ := s
  obtain ⟨h,hh,e⟩ := go _ start
  exact ⟨h,⟨S,hh,go⟩,e⟩

theorem OnRow.board (s : OnRow F n g) : BoardAt F n g := by
  obtain ⟨_,_,e⟩ := s.more
  exact e.positions.1

theorem Row.exists (r : Row F n) : ∃ g, OnRow F n g := by
  obtain ⟨S,⟨g,hg⟩,go⟩ := r
  exact ⟨g,S,hg,go⟩

/-- One legal input blocks *all* in-class winning replies into
*every* available adjoining board in this row. -/
theorem blocked (r : Row F n) (cut : Cut F n) :
    ∃ g a, OnRow F n g ∧ Input F g a ∧
      ∀ h, OnRow F n h → Edge F n g h → ∀ b, Pass F g a b → ¬Input F h b := by
  obtain ⟨g,onrow⟩ := r.exists
  obtain ⟨a,ha⟩ := onrow.board.ready
  obtain ⟨u,m,⟨row,ok⟩,stuck⟩ := cut (fun h b ↦ OnRow F n h ∧ Input F h b) ⟨g,a,onrow,ha⟩
  exact ⟨u,m,row,ok,fun h mem e b play legal ↦ stuck h b e play ⟨mem,legal⟩⟩

end Chess.Relay
