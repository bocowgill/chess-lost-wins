module

public import ChessPerfectPlay.Chess5154.Deadline

@[expose] public section

/-!
# The complete first move of each player

All twenty legal first moves are covered. For each of them Black has the same twenty
legal replies. The 400 continuations still carry their real turn, castling rights,
en-passant target and clock. They are *not* asserted to be draws.
-/

namespace Chess.Opening

open Exec

/-- A direct list of the sixteen pawn moves and four knight moves. -/
def white : List Ply := [
  ⟨⟨0,1⟩, ⟨0,2⟩, none⟩, ⟨⟨0,1⟩, ⟨0,3⟩, none⟩,
  ⟨⟨1,0⟩, ⟨0,2⟩, none⟩, ⟨⟨1,0⟩, ⟨2,2⟩, none⟩,
  ⟨⟨1,1⟩, ⟨1,2⟩, none⟩, ⟨⟨1,1⟩, ⟨1,3⟩, none⟩,
  ⟨⟨2,1⟩, ⟨2,2⟩, none⟩, ⟨⟨2,1⟩, ⟨2,3⟩, none⟩,
  ⟨⟨3,1⟩, ⟨3,2⟩, none⟩, ⟨⟨3,1⟩, ⟨3,3⟩, none⟩,
  ⟨⟨4,1⟩, ⟨4,2⟩, none⟩, ⟨⟨4,1⟩, ⟨4,3⟩, none⟩,
  ⟨⟨5,1⟩, ⟨5,2⟩, none⟩, ⟨⟨5,1⟩, ⟨5,3⟩, none⟩,
  ⟨⟨6,0⟩, ⟨5,2⟩, none⟩, ⟨⟨6,0⟩, ⟨7,2⟩, none⟩,
  ⟨⟨6,1⟩, ⟨6,2⟩, none⟩, ⟨⟨6,1⟩, ⟨6,3⟩, none⟩,
  ⟨⟨7,1⟩, ⟨7,2⟩, none⟩, ⟨⟨7,1⟩, ⟨7,3⟩, none⟩]

def black : List Ply := [
  ⟨⟨0,6⟩, ⟨0,4⟩, none⟩, ⟨⟨0,6⟩, ⟨0,5⟩, none⟩,
  ⟨⟨1,6⟩, ⟨1,4⟩, none⟩, ⟨⟨1,6⟩, ⟨1,5⟩, none⟩,
  ⟨⟨1,7⟩, ⟨0,5⟩, none⟩, ⟨⟨1,7⟩, ⟨2,5⟩, none⟩,
  ⟨⟨2,6⟩, ⟨2,4⟩, none⟩, ⟨⟨2,6⟩, ⟨2,5⟩, none⟩,
  ⟨⟨3,6⟩, ⟨3,4⟩, none⟩, ⟨⟨3,6⟩, ⟨3,5⟩, none⟩,
  ⟨⟨4,6⟩, ⟨4,4⟩, none⟩, ⟨⟨4,6⟩, ⟨4,5⟩, none⟩,
  ⟨⟨5,6⟩, ⟨5,4⟩, none⟩, ⟨⟨5,6⟩, ⟨5,5⟩, none⟩,
  ⟨⟨6,6⟩, ⟨6,4⟩, none⟩, ⟨⟨6,6⟩, ⟨6,5⟩, none⟩,
  ⟨⟨6,7⟩, ⟨5,5⟩, none⟩, ⟨⟨6,7⟩, ⟨7,5⟩, none⟩,
  ⟨⟨7,6⟩, ⟨7,4⟩, none⟩, ⟨⟨7,6⟩, ⟨7,5⟩, none⟩]

theorem sizes : white.length = 20 ∧ white.Nodup ∧ black.length = 20 ∧ black.Nodup := by
  decide +kernel

theorem first : moves initialPosition = white := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem replies_test :
    (white.all fun a ↦ decide (moves (play initialPosition a) = black)) = true := by
  decide +kernel

theorem first_iff (a : Ply) : IsLegalPly initialPosition a ↔ a ∈ white := by
  rw [← mem_moves, first]

theorem reply_iff {a : Ply} (ha : a ∈ white) (b : Ply) :
    IsLegalPly (applyPly initialPosition a) b ↔ b ∈ black := by
  have eq := of_decide_eq_true (List.all_eq_true.mp replies_test a ha)
  rw [← mem_moves, ← play_eq, eq]

/-- The exact position after these two plies. -/
def pair (a b : Ply) : Position := play (play initialPosition a) b

end Chess.Opening
