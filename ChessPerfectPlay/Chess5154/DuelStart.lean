module

public import ChessPerfectPlay.Chess5154.Duel

@[expose] public section

/-!
# An initial pair regardless of which player supposedly wins

For White use two copies of the initial game. For Black use a
one-ply game and a three-ply game. The second begins with a knight
move, a winning reply and a knight retreat. Neither history contains
any fictitious ply or unilateral extra move.
-/

namespace Chess.Initiative

open Mirror Median Relay Tempo.Grid Opening

noncomputable def shortGame (a : Move) := Game.initial.play (act a)
noncomputable def twoPly (i : Jump) (a : Move) := (shortGame (K i)).play (reply a)
noncomputable def longGame (i : Jump) (a : Move) := (twoPly i a).play (undo i)

theorem ready : Army .white .initial := ⟨.initial,rfl,.initial⟩

theorem white_start (yes : Wins .white) : Contest .white .initial .initial := by
  have left : Attack .white .initial := ⟨ready,WinsFrom.initial.mpr yes⟩
  exact ⟨left,left,Between.of_full (Tandem.first yes).facing.1 (Tandem.first yes).facing.2⟩

variable {i : Jump} {a : Move}

theorem first_army (yes : Wins .black) (a : Move) : Attack .black (shortGame a) := by
  have leg := (first_iff _).mpr (row a)
  have h := WinsFrom.initial.mpr yes
  have live := h.live (fun mate ↦ mate.2 ⟨_,leg⟩)
  exact ⟨ready.advance live (a := act a) ⟨leg,low_first (row a)⟩,h.reply (by decide) leg⟩

theorem two_army (yes : Wins .black) (h : Value .black (K i) a) :
    Army .white (twoPly i a) ∧ WinsFrom .black (twoPly i a) := by
  have first := first_army yes (K i)
  have hl : IsLegalPly (shortGame (K i)).current (send .black (act a)) :=
    (reply_iff (row (K i)) _).mpr (col a)
  have next : Army .white (twoPly i a) :=
    first.toArmy.advance first.live (a := act a) ⟨legal.mp hl,low_first (row a)⟩
  have len : (twoPly i a).previous.length = 2 := rfl
  have small := next.full.reachable.sequence.clock
  have eq : (twoPly i a).current = pair (act (K i)) (reply a) := by
    simp only [pair,Exec.play_eq]; rfl
  refine ⟨next,(History.short _ next.full.reachable (by omega)).mpr ?_⟩
  rw [eq]; exact h

theorem long_army (yes : Wins .black) (h : Value .black (K i) a) :
    Attack .black (longGame i a) := by
  obtain ⟨left,win⟩ := two_army yes h
  have leg := return_legal i a
  simp only [pair,Exec.play_eq] at leg
  have alive := win.live fun mate ↦ mate.2 ⟨_,leg⟩
  have low : Low (undo i).dst := by fin_cases i <;> unfold Low <;> decide
  exact ⟨left.advance alive (a := undo i) ⟨leg,low⟩,win.reply (by rw [left.onMove]; decide) leg⟩

theorem reflected (i : Jump) (a : Move) :
    pos (longGame i a).current = ahead a ∧ (shortGame a).current = firstBoard a := by
  constructor
  · rw [←compared i a]
    simp only [returned,pair,Exec.play_eq]; rfl
  rw [firstBoard,Exec.play_eq]; rfl

theorem black_start (yes : Wins .black) (h : Value .black (K i) a) :
    Contest .black (shortGame a) (longGame i a) := by
  refine ⟨first_army yes a,long_army yes h,?_⟩
  obtain ⟨l,r⟩ := reflected i a
  simp only [orient,l,r]
  exact Between.of_full rfl rfl

/-- All four choices of knight give a pair. The opponent on move is
allowed to use different winning replies against different knights. -/
theorem knight (yes : Wins .black) (i : Jump) :
    ∃ a, Value .black (K i) a ∧ Contest .black (shortGame a) (longGame i a) := by
  obtain ⟨a,h⟩ := black_wins.mp yes (K i)
  exact ⟨a,h,black_start yes h⟩

end Chess.Initiative
