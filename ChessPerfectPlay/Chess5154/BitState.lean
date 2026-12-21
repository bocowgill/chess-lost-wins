module

public import ChessPerfectPlay.Chess5154.Bits

@[expose] public section

/-!
# Updating a family of bitboards

The index is polymorphic in the query to permit combined sets such as
all queens and rooks of one color. The link to a position is required
for every query, including at empty squares.
-/

namespace Chess.Bits

abbrev Query := Option Piece → Bool
abbrev Atlas := Query → ℕ

def Fits (a : Atlas) (b : Board) : Prop := ∀ f x, has (a f) x = f (b x)

def build (b : Board) : Atlas := fun f ↦ mask fun x ↦ f (b x)

theorem known (b : Board) : Fits (build b) b := fun _ _ ↦ has_mask ..

def write (a : Atlas) (x : Square) (w : Option Piece) : Atlas :=
  fun f ↦ put (a f) x (f w)

theorem update {a : Atlas} {b : Board} (ok : Fits a b) (x : Square) (w : Option Piece) :
    Fits (write a x w) (fun y ↦ if y = x then w else b y) := by
  intro f y
  simp only [write,has_put,ok f y]
  split <;> rfl

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (p : Position) (pc : Piece) (m : Ply) : Decidable (IsEnPassant p pc m) := by
  unfold IsEnPassant
  infer_instance

def change (p : Position) (a : Atlas) (m : Ply) : Atlas :=
  match p.board m.src with
  | none => a
  | some pc =>
    let first :=
      match castleSide? pc m with
      | some s =>
        write (write a (rookHome pc.color s) none) (castleRookDestination pc.color s)
          (some ⟨pc.color,.rook⟩)
      | none =>
        if IsEnPassant p pc m then write a (enPassantCapturedSquare m) none else a
    write (write first m.src none) m.dst (some (movedPiece pc m))

variable {p : Position} {a : Atlas}

theorem after (ok : Fits a p.board) (m : Ply) : Fits (change p a m) (applyBoard p m) := by
  intro f x
  unfold change applyBoard
  cases p.board m.src with
  | none => exact ok _ _
  | some pc =>
    simp only
    cases castleSide? pc m with
    | some s =>
      simp only [write,has_put,ok f x]
      split_ifs <;> rfl
    | none =>
      by_cases ep : IsEnPassant p pc m <;>
        simp only [ep,ite_true,true_and,ite_false,false_and,write,has_put,ok f x] <;>
        split_ifs <;> rfl

theorem progress (ok : Fits a p.board) (m : Ply) : Fits (change p a m) (applyPly p m).board :=
  after ok m

def occupied : Query := Option.isSome

def owned (c : Color) : Query := fun w ↦ w.any (fun pc ↦ decide (pc.color = c))

def on (c : Color) (k : PieceKind) : Query := fun w ↦ decide (w = some ⟨c,k⟩)

def slide (c : Color) (k : PieceKind) : Query := fun w ↦
  decide (w = some ⟨c,k⟩ ∨ w = some ⟨c,.queen⟩)

end Chess.Bits
