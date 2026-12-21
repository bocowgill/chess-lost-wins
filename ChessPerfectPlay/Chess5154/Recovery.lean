module

public import ChessPerfectPlay.Chess5154.FirstLoss

@[expose] public section

/-!
# Absorbing sacrifices before a defender's first loss

In the west, successive landings on d6, c7 and d8 are met by c7xd6,
Qd8xc7 and Nc6xd8. In the east the g-pawn, bishop and rook do the
corresponding work. The eastern rook may already have taken on g8.
The other rook can always shuttle, including after taking a man.
-/

namespace Chess.Battery

open Cover Exec

inductive Left
  | start
  | pawn
  | queen
  | knight
  deriving DecidableEq

inductive Right
  | start (moved : Bool)
  | pawn (moved : Bool)
  | bishop (moved : Bool)
  | rook
  deriving DecidableEq

inductive Posture
  | full
  | smaller (l : Left) (r : Right)

structure Post where
  phase : Posture
  westRook : Bool

def reduced (d : Color) (l : Left) (r : Right) (b : Bool) : Mask := fun s ↦
  let man := fun k ↦ some (some (Piece.mk d k))
  match s.file.val, row d s with
  | 0,7 => if b then some none else man .rook
  | 1,7 => if b then man .rook else some none
  | 2,7 => man .bishop
  | 3,7 => match l with
    | .start | .pawn => man .queen
    | .queen => some none
    | .knight => man .knight
  | 4,7 => man .king
  | 5,7 => match r with
    | .start _ | .pawn _ => man .bishop
    | .bishop _ => some none
    | .rook => man .rook
  | 6,7 => match r with
    | .start moved | .pawn moved | .bishop moved => if moved then man .rook else some none
    | .rook => none
  | 7,7 => match r with
    | .start false | .pawn false | .bishop false => man .rook
    | _ => none
  | 2,6 => match l with
    | .start => man .pawn
    | .pawn => some none
    | .queen | .knight => man .queen
  | 3,6 | 4,6 | 5,6 => man .pawn
  | 6,6 => match r with
    | .start _ => man .pawn
    | .pawn _ => some none
    | .bishop _ | .rook => man .bishop
  | 2,5 => if l = .knight then none else man .knight
  | 3,5 => if l = .start then some none else man .pawn
  | 5,5 => match r with
    | .start _ => some none
    | _ => man .pawn
  | _,_ => none

def layer (d : Color) (i : Post) : Mask :=
  match i.phase with
  | .full => guard d i.westRook
  | .smaller l r => reduced d l r i.westRook

def intercept (d : Color) (i : Post) (y : Square) : Option (Post × Square) :=
  let b := i.westRook
  let (l,r) := match i.phase with
    | .full => (Left.start,Right.start false)
    | .smaller l r => (l,r)
  let take := fun f j l' r' ↦ some (Post.mk (.smaller l' r') b,cell d f j)
  let idle := some (Post.mk (.smaller l r) (!b), (shuffle d b).src)
  match y.file.val, row d y with
  | 0,7 => if b then idle else none
  | 1,7 => if b then none else idle
  | 1,5 => take 0 6 l r
  | 6,5 => take 7 6 l r
  | 3,5 => if l = .start then take 2 6 .pawn r else none
  | 2,6 => if l = .pawn then take 3 7 .queen r else none
  | 3,7 => if l = .queen then take 2 5 .knight r else none
  | 5,5 => match r with
    | .start moved => take 6 6 l (.pawn moved)
    | _ => none
  | 6,6 => match r with
    | .pawn moved => take 5 7 l (.bishop moved)
    | _ => none
  | 5,7 => match r with
    | .bishop moved => take (if moved then 6 else 7) 7 l .rook
    | _ => none
  | 6,7 => match r with
    | .start false => take 7 7 l (.start true)
    | .pawn false => take 7 7 l (.pawn true)
    | .bishop false => take 7 7 l (.bishop true)
    | _ => none
  | _,_ => none

def fallbackBook (d : Color) : Book Post where
  mask := layer d
  waitMove i := (⟨i.phase,!i.westRook⟩,(shuffle d i.westRook).src,(shuffle d i.westRook).dst)
  counter := intercept d

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem full_test (d : Color) (b : Bool) :
    (fallbackBook d).checkState d ⟨.full,b⟩ = true := by
  cases d <;> cases b <;> decide +kernel

theorem reduced_test (d : Color) (l : Left) (r : Right) (b : Bool) :
    (fallbackBook d).checkState d ⟨.smaller l r,b⟩ = true := by
  cases r <;> (try rename_i moved; cases moved) <;>
    cases d <;> cases l <;> cases b <;> decide +kernel

theorem all_test (d : Color) (i : Post) : (fallbackBook d).checkState d i = true := by
  obtain ⟨phase,b⟩ := i
  cases phase
  · exact full_test _ _
  · exact reduced_test _ _ _ _

def recovery (d : Color) := (fallbackBook d).certify d (all_test d)

end Chess.Battery
