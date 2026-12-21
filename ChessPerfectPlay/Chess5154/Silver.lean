module

public import ChessPerfectPlay.Chess5154.Blind

@[expose] public section

/-!
# A straight-line solution to the Silverman 4×4 initial array
-/

namespace Chess.Small.Silver

/- Coordinates a4–d7 represent a1–d4 of the small game. The origin is
chosen so that embedding into the orthodox board is the identity on cells.
Single pawn advances, orthodox captures, local promotions, no castling. -/
open Line

def box : Rect := ⟨0,3,3,6⟩
def rules := mini box true
def four : Generator rules := ⟨moves box true,legal box true,mem_moves box true,legal_iff box true⟩

def rank (c : Color) (x : BoardIndex) : Option Piece :=
  some ⟨c,match x.val with | 1 => .queen | 2 => .king | _ => .rook⟩

def diagram : Position :=
  ⟨fun s ↦ if 4 ≤ s.file.val then none else
    match s.rank.val with
    | 3 => rank .white s.file
    | 4 => some ⟨.white,.pawn⟩
    | 5 => some ⟨.black,.pawn⟩
    | 6 => rank .black s.file
    | _ => none, .white, ⟨false,false,false,false⟩, none, 0⟩

def first := move 0 4 1 5
def second := move 2 4 1 5
def third := move 1 4 2 5
def fourth := move 1 3 0 4

def moves4 := [first,second,third,fourth]
def win := Script.Blind.put moves4 .stop

def queen := move 1 6 1 5
def sidestep := move 2 6 1 6
def grab := move 2 6 1 5
def back := move 1 5 2 6

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem compact : win.height = 4 ∧ win.tests = 0 ∧
    Script.run four win diagram first = true := by decide +kernel

theorem solved : MateBy rules .white 4 diagram := Script.sound rfl compact.2.2

theorem value : Holds rules .white diagram ∧ ¬ Holds rules .black diagram :=
  ⟨solved.holds,solved.defeats⟩

/-- The usual split is a real choice for Black. The same third move
covers the king on either square. -/
theorem fork :
    let p := replay diagram [first,queen,second]
    (four.list p).length = 2 ∧ four.ok p grab = true ∧ four.ok p sidestep = true ∧
    (four.list (replay p [sidestep,third])).isEmpty = true ∧
    four.list (replay p [grab,third]) = [back] := by decide +kernel

end Chess.Small.Silver
