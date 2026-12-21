module

public import ChessPerfectPlay.Chess5154.MarathonFinish

@[expose] public section

/-! # Exact statements for the full-army, alternating-winning segment -/

namespace Chess.Marathon

open Small.Wing.Run

/-- Explicit finite coordinates used for the opening and fixed plans. -/
def index (n : Nat) : BoardIndex := ⟨n % 8, Nat.mod_lt n (Nat.succ_pos 7)⟩
def move (f r g t : Nat) : Ply := ⟨⟨index f,index r⟩,⟨index g,index t⟩,none⟩

/-- Sixty legal half-moves from the usual starting position. -/
def opening : List Ply := [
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
noncomputable def replay (g : Game) (ms : List Ply) := ms.foldl Game.play g
noncomputable def base : Game := replay .initial opening

/-- The same four instructions in the left wing, reflected for Black.
The sequence may finish early at checkmate. -/
def attackMoves (d : Color) : List Ply :=
  Color.casesOn d [move 0 3 1 4, move 2 3 1 4, move 1 3 2 4, move 1 2 0 3]
    [move 0 4 1 3, move 2 4 1 3, move 1 4 2 3, move 1 5 0 4]

/-- Clock-free board statement for a prescribed mating list. The attacker
chooses the next listed move, and every opposing legal reply is covered.
At a nonterminal opponent node a legal move must exist. -/
def FixedMate (p : Position) (xs : List Ply) : Prop :=
  List.rec (motive := fun _ ↦ Position → Prop)
    (fun _ ↦ False)
    (fun m _ later state ↦
      IsLegalPly state m ∧
      let q := applyPly state m
      (IsCheckmate q ∨ (HasLegalPly q ∧
        ∀ r, IsLegalPly q r → later (applyPly q r)))) xs p

def StrategyPoint (g : Game) : Prop :=
  WinsFrom g.current.turn g ∧ FixedMate g.current (attackMoves g.current.turn)

def spanLengths (P : Game → Prop) : Set Nat := {n | ∃ u, Chain P base n u}
def mateMove : Ply := move 5 3 4 1
def drawMove : Ply := move 5 7 7 6

end Chess.Marathon
