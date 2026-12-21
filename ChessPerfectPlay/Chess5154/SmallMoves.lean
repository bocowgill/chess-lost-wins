module

public import ChessPerfectPlay.Chess5154.SmallSafety

@[expose] public section

/-!
# Executable play for Gardner coordinates

The lists contain exactly the legal plies, including underpromotions.
The board update is shared with orthodox chess. The path checker
verifies a cooperative line and has no adversarial conclusion.
-/

namespace Chess.Small

open Exec

instance (a b s : ℕ) : Decidable (StrictlyBetween a b s) := by
  unfold StrictlyBetween; infer_instance

instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment; infer_instance

instance (b : Board) (x y : Square) : Decidable (PathClear b x y) :=
  decidable_of_iff ((squares.all fun s ↦
    decide (OnOpenSegment x y s → b s = none)) = true) (by simp [PathClear,imp_iff_not_or])

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (b : Board) (v : Piece) (x y : Square) :
    Decidable (PieceAttacks b v x y) := by
  unfold PieceAttacks
  cases v.kind <;> simp only <;> infer_instance

instance (b : Board) (c : Color) (x y : Square) : Decidable (IsPawnAdvance b c x y) := by
  unfold IsPawnAdvance
  cases c <;> simp only <;> infer_instance

instance (b : Board) (v : Piece) (x y : Square) :
    Decidable (IsPawnCapture b v x y) :=
  decidable_of_iff (PawnAttacks v.color x y ∧ ((b y).any fun w ↦
    decide (w.color = v.color.other ∧ w.kind ≠ .king)) = true)
    (by simp [IsPawnCapture,Option.any_eq_true])

instance (p : Position) (m : Ply) : Decidable (DestinationAllowed p m) := by
  unfold DestinationAllowed
  cases p.board m.dst <;> simp only <;> infer_instance

instance (p : Position) (v : Piece) (m : Ply) : Decidable (Motion p v m) := by
  unfold Motion
  split <;> infer_instance

def promo (r : Rect) (b : Bool) (v : Piece) (m : Ply) :=
  if v.kind = .pawn ∧ m.dst.rank.val = r.last v.color then
    m.promotion.any fun k ↦ decide (k ≠ .king ∧ k ≠ .pawn ∧ (k = .bishop → b = true))
  else decide (m.promotion = none)

theorem promo_ok (r : Rect) (b : Bool) (v : Piece) (m : Ply) :
    promo r b v m = true ↔ Promotion r b v m := by
  unfold promo Promotion
  split <;> simp [Option.any_eq_true,imp_iff_not_or]

def legal (r : Rect) (b : Bool) (p : Position) (m : Ply) :=
  decide (r.on m.src ∧ r.on m.dst) &&
  ((p.board m.src).any fun v ↦
    decide (v.color = p.turn ∧ m.src ≠ m.dst ∧ DestinationAllowed p m) &&
      promo r b v m && decide (Motion p v m)) &&
  !inCheck (afterBoard p m) p.turn

theorem legal_iff (r : Rect) (b : Bool) (p : Position) (m : Ply) :
    legal r b p m = true ↔ (mini r b).legal p m := by
  simp [legal,mini,Legal,promo_ok,Option.any_eq_true,and_assoc,←Bool.not_eq_true]

def requests (r : Rect) (v : Piece) (y : Square) : List (Option PieceKind) :=
  if v.kind = .pawn ∧ y.rank.val = r.last v.color then
    [some .queen,some .rook,some .bishop,some .knight]
  else [none]

theorem asked {r : Rect} {b : Bool} {v : Piece} {m : Ply} (h : Promotion r b v m) :
    m.promotion ∈ requests r v m.dst := by
  unfold Promotion at h
  unfold requests
  split_ifs at h ⊢
  · obtain ⟨k,e,a,b,_⟩ := h
    rw [e]
    cases k <;> simp_all
  simp_all

def choices (r : Rect) (p : Position) (x : Square) : List Ply :=
  match p.board x with
  | none => []
  | some v =>
    if v.color = p.turn then
      (squares.filter fun y ↦ decide (r.on y)).flatMap fun y ↦
        (requests r v y).map fun k ↦ ⟨x,y,k⟩
    else []

def moves (r : Rect) (b : Bool) (p : Position) :=
  (squares.flatMap (choices r p)).filter (legal r b p)

theorem mem_moves (r : Rect) (b : Bool) (p : Position) (m : Ply) :
    m ∈ moves r b p ↔ (mini r b).legal p m := by
  simp only [moves,List.mem_filter,legal_iff,and_iff_right_iff_imp]
  rintro ⟨_,finish,⟨v,on,col,_,_,pr,_⟩,_⟩
  refine List.mem_flatMap.mpr ⟨m.src,mem_squares _,?_⟩
  simp only [choices,on,col,ite_true]
  exact List.mem_flatMap.mpr ⟨m.dst,by simp [finish],
    List.mem_map.mpr ⟨_,asked pr,rfl⟩⟩

def replay (p : Position) (xs : List Ply) := xs.foldl play p

def trace (r : Rect) (b : Bool) (p : Position) : List Ply → Bool
  | [] => true
  | m::ms => legal r b p m && trace r b (play p m) ms

theorem path {r : Rect} {b : Bool} {p : Position} {xs : List Ply} (ok : trace r b p xs) :
    Path (mini r b) p (replay p xs) := by
  induction xs generalizing p with
  | nil => exact .refl
  | cons m ms ih =>
    simp only [trace,Bool.and_eq_true,legal_iff] at ok
    exact (ih ok.2).head ⟨m,ok.1,(play_eq p m).symm⟩

/-- Indexed from b2 in the supporting score files. -/
def start : Position := ⟨fun s ↦
  if gardner.rect.on s then
    let k : PieceKind := match s.file.val with
      | 1 => .rook
      | 2 => .knight
      | 3 => .bishop
      | 4 => .queen
      | _ => .king
    match s.rank.val with
    | 1 => some ⟨.white,k⟩
    | 2 => some ⟨.white,.pawn⟩
    | 4 => some ⟨.black,.pawn⟩
    | 5 => some ⟨.black,k⟩
    | _ => none
  else none,.white,⟨false,false,false,false⟩,none,0⟩

end Chess.Small
