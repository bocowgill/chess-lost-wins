module

public import ChessPerfectPlay.Chess5154.Inaccessible
public import ChessPerfectPlay.Chess5154.Formation

@[expose] public section

/-!
# Two states with a response to every intrusion

Both sides can keep all men at home except for the two knights and
a rook which shuffles between the first two files. At the first
landing on any observed square there is a legal capture in reply.
The proof does not assume that the hostile move was a capture.
-/

namespace Chess.Battery

open Cover Exec

def guard (d : Color) (r : Bool) : Mask := fun s ↦
  let man := fun k ↦ some (some (Piece.mk d k))
  match s.file.val, row d s with
  | 0,7 => if r then some none else man .rook
  | 1,7 => if r then man .rook else some none
  | 2,7 | 5,7 => man .bishop
  | 3,7 => man .queen
  | 4,7 => man .king
  | 6,7 => some none
  | 7,7 => man .rook
  | _,6 => man .pawn
  | 2,5 | 7,5 => man .knight
  | 1,5 | 3,5 | 5,5 | 6,5 => some none
  | _,_ => none

def shuffle (d : Color) (r : Bool) : Ply :=
  ⟨cell d (if r then 1 else 0) 7, cell d (if r then 0 else 1) 7,none⟩

def refute (d : Color) (r : Bool) (y : Square) : Option Square :=
  let atSq := fun f k ↦ some (cell d f k)
  match y.file.val, row d y with
  | 0,7 => if r then atSq 1 7 else none
  | 1,7 => if r then atSq 2 5 else atSq 0 7
  | 2,7 => atSq 3 7
  | 3,7 => atSq 2 5
  | 5,7 | 6,7 => atSq 7 7
  | 0,6 | 4,6 => atSq 2 5
  | 1,6 | 3,6 => atSq 2 7
  | 2,6 => atSq 3 7
  | 5,6 => atSq 7 5
  | 6,6 => atSq 5 7
  | 7,6 => atSq 7 7
  | 1,5 => atSq 0 6
  | 2,5 => atSq 1 6
  | 3,5 => atSq 2 6
  | 5,5 | 7,5 => atSq 6 6
  | 6,5 => atSq 7 6
  | _,_ => none

def landing (t : Mask) (d : Color) (y : Square) (o : Option Square) : Bool :=
  match t y with
  | none => true
  | some v =>
    match o with
    | none => v.any fun pc ↦ decide (pc.kind = .king) || blocked t y
    | some x =>
      (t x).join.any fun pc ↦
        let u := t.shift x y pc
        checkTransfer d t u x y false && checkSecure d u

def test (d : Color) (r : Bool) : Bool :=
  let t := guard d r
  let m := shuffle d r
  checkSecure d t && noEntry t d &&
  (decide (t m.dst = some none) && checkTransfer d t (guard d (!r)) m.src m.dst true) &&
  squares.all fun y ↦ landing t d y (refute d r y)

set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

theorem checked (d : Color) (r : Bool) : test d r = true := by
  cases d <;> cases r <;> decide +kernel

theorem size (d : Color) (r : Bool) :
    Roster.count d (fun s ↦ (guard d r s).join) = 16 ∧
    (squares.filter fun s ↦ (guard d r s).isSome).length = 22 ∧
    (squares.filter fun s ↦ (refute d r s).isSome).length = (if r then 20 else 19) := by
  cases d <;> cases r <;> decide +kernel

end Chess.Battery
