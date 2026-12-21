module

public import ChessPerfectPlay.Chess5154.WingCore
public import ChessPerfectPlay.Chess5154.LongTrace

@[expose] public section

/-!
# An ordinary game with two ranks of latent pawn moves
-/

namespace Chess.Small.Wing.Run

open Line
def march : List Ply := [
  move 3 1 3 3, move 3 6 3 4, move 2 0 3 1, move 2 7 3 6, move 3 1 1 3,
  move 3 6 1 4, move 1 3 2 4, move 1 4 2 3, move 2 4 1 5, move 2 3 1 2,
  move 0 1 0 3, move 0 6 0 4, move 1 0 2 2, move 1 7 2 5, move 1 5 0 6,
  move 1 2 0 1, move 4 1 4 2, move 4 6 4 5, move 5 0 1 4, move 5 7 1 3,
  move 1 4 0 5, move 1 3 0 2, move 1 1 1 2, move 1 6 1 5, move 0 5 1 6,
  move 0 2 1 1, move 1 6 2 7, move 1 1 2 0, move 2 2 4 1, move 2 5 4 6,
  move 4 1 6 2, move 4 6 6 5, move 2 1 2 3, move 2 6 2 4, move 4 0 4 1,
  move 4 7 4 6, move 4 1 3 2, move 4 6 3 5, move 3 2 2 2, move 3 5 2 5,
  move 0 6 1 7, move 0 1 1 0, move 0 0 0 2, move 0 7 0 5, move 3 0 2 1,
  move 3 7 2 6, move 6 0 5 2, move 6 7 5 5, move 7 0 3 0, move 7 7 3 7,
  move 3 0 3 2, move 3 7 3 5, move 5 2 6 0, move 5 5 6 7, move 6 0 7 2,
  move 6 7 7 5, move 1 2 1 3, move 1 5 1 4, move 2 1 1 2, move 2 6 1 5]
def here := run .initial march

set_option maxRecDepth 45000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem cleanRoute : History.through .initial march = true := by decide +kernel
theorem opened : Core here.current := core (by decide +kernel)
theorem time : here.current.halfmoveClock = 2 := by decide +kernel
theorem armies (c : Color) : Roster.count c here.current.board = 16 := by
  cases c <;> decide +kernel

theorem atStart : Reachable here ∧ Live here := by
  obtain ⟨has,nd⟩ := opened.possible
  obtain ⟨r,low,_⟩ := History.replay cleanRoute .initial nd
  exact ⟨r,History.still r.sequence low has nd⟩

end Chess.Small.Wing.Run
