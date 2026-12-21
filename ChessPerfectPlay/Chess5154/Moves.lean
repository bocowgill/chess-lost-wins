module

public import ChessPerfectPlay.Chess5154.Key

@[expose] public section

/-!
# Executable board play

The source supplies predicates and noncomputable board updates. Here finite Boolean tests
and constructive decisions implement those same predicates. Each equality below is about
the original declaration. In particular a move exposing one's king is never enumerated.
-/

namespace Chess.Exec

def indices : List BoardIndex := [0, 1, 2, 3, 4, 5, 6, 7]

def squares : List Square :=
  indices.flatMap fun f ↦ indices.map fun r ↦ ⟨f, r⟩

@[simp] theorem mem_indices (i : BoardIndex) : i ∈ indices := by
  fin_cases i <;> decide

@[simp] theorem mem_squares (x : Square) : x ∈ squares := by
  obtain ⟨f,r⟩ := x
  exact List.mem_flatMap.mpr ⟨f, mem_indices f, List.mem_map.mpr ⟨r, mem_indices r, rfl⟩⟩

instance (a b s : ℕ) : Decidable (StrictlyBetween a b s) := by
  unfold StrictlyBetween
  infer_instance

instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment
  infer_instance

instance (b : Board) (x y : Square) : Decidable (PathClear b x y) :=
  decidable_of_iff ((squares.all fun s ↦
    decide (OnOpenSegment x y s → b s = none)) = true) (by simp [PathClear, imp_iff_not_or])

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (b : Board) (pc : Piece) (x y : Square) :
    Decidable (PieceAttacks b pc x y) := by
  unfold PieceAttacks
  cases pc.kind <;> simp only <;> infer_instance

def attacked (b : Board) (c : Color) (x : Square) : Bool :=
  squares.any fun s ↦ (b s).any fun pc ↦ decide (pc.color = c ∧ PieceAttacks b pc s x)

@[simp] theorem attacked_iff (b : Board) (c : Color) (x : Square) :
    attacked b c x = true ↔ IsAttackedBy b c x := by
  simp [attacked, IsAttackedBy, Option.any_eq_true]

instance (b : Board) (c : Color) (x : Square) : Decidable (IsAttackedBy b c x) :=
  decidable_of_iff _ (attacked_iff b c x)

def inCheck (b : Board) (c : Color) : Bool :=
  squares.any fun s ↦ decide (b s = some ⟨c, .king⟩) && attacked b c.other s

@[simp] theorem inCheck_iff (b : Board) (c : Color) : inCheck b c = true ↔ InCheck b c := by
  simp [inCheck, InCheck]

instance (p : Position) (pc : Piece) (m : Ply) : Decidable (IsEnPassant p pc m) := by
  unfold IsEnPassant
  infer_instance

instance (b : Board) (c : Color) (x y : Square) :
    Decidable (IsPawnAdvance b c x y) := by
  unfold IsPawnAdvance
  cases c <;> simp only <;> infer_instance

instance (b : Board) (c : Color) (x y : Square) :
    Decidable (IsPawnDoubleAdvance b c x y) := by
  unfold IsPawnDoubleAdvance
  cases c <;> simp only <;> infer_instance

instance (b : Board) (pc : Piece) (x y : Square) :
    Decidable (IsPawnCapture b pc x y) :=
  decidable_of_iff (PawnAttacks pc.color x y ∧ ((b y).any fun v ↦
    decide (v.color = pc.color.other ∧ v.kind ≠ .king)) = true)
    (by simp [IsPawnCapture, Option.any_eq_true])

def promotes (pc : Piece) (y : Square) : Bool :=
  decide (pc.kind = .pawn) && match pc.color with
    | .white => decide (y.rank = 7)
    | .black => decide (y.rank = 0)

def promotionOK (pc : Piece) (m : Ply) : Bool :=
  if promotes pc m.dst then m.promotion.any (fun k ↦ decide (k ≠ .king ∧ k ≠ .pawn))
  else decide (m.promotion = none)

@[simp] theorem promotion_iff (pc : Piece) (m : Ply) :
    promotionOK pc m = true ↔ ValidPromotion pc m := by
  obtain ⟨c, k⟩ := pc
  cases c <;> simp [promotionOK, promotes, ValidPromotion, Option.any_eq_true]

instance (p : Position) (m : Ply) : Decidable (DestinationAllowed p m) := by
  unfold DestinationAllowed
  cases p.board m.dst <;> simp only <;> infer_instance

instance (p : Position) (pc : Piece) (m : Ply) : Decidable (IsCastling p pc m) := by
  unfold IsCastling
  letI : Fintype CastleSide :=
    ⟨{.kingside, .queenside}, fun s ↦ by cases s <;> decide⟩
  exact Fintype.decidableExistsFintype

instance (p : Position) (pc : Piece) (m : Ply) :
    Decidable (PieceMovement p pc m) := by
  unfold PieceMovement
  cases pc.kind <;> simp only <;> infer_instance

def pseudo (p : Position) (m : Ply) : Bool :=
  (p.board m.src).any fun pc ↦
    decide (pc.color = p.turn ∧ m.src ≠ m.dst ∧ DestinationAllowed p m) &&
      promotionOK pc m && decide (PieceMovement p pc m)

@[simp] theorem pseudo_iff (p : Position) (m : Ply) : pseudo p m = true ↔ IsPseudoLegal p m := by
  simp [pseudo, Option.any_eq_true, IsPseudoLegal, and_assoc]

/-- Executable realization of the original board update on all inputs. -/
def afterBoard (p : Position) (m : Ply) : Board :=
  match p.board m.src with
  | none => p.board
  | some pc => fun s ↦
    if s = m.dst then some (movedPiece pc m)
    else if s = m.src then none
    else match castleSide? pc m with
    | some side =>
      if s = castleRookDestination pc.color side then some ⟨pc.color, .rook⟩
      else if s = rookHome pc.color side then none
      else p.board s
    | none => if IsEnPassant p pc m ∧ s = enPassantCapturedSquare m then none else p.board s

@[simp] theorem afterBoard_eq (p : Position) (m : Ply) :
    afterBoard p m = applyBoard p m := by
  funext s
  unfold afterBoard applyBoard
  cases p.board m.src with
  | none => rfl
  | some pc =>
    simp only
    cases castleSide? pc m <;> simp only
    split_ifs <;> rfl

def legal (p : Position) (m : Ply) : Bool :=
  pseudo p m && !inCheck (afterBoard p m) p.turn

@[simp] theorem legal_iff (p : Position) (m : Ply) : legal p m = true ↔ IsLegalPly p m := by
  simp [legal, IsLegalPly, ← Bool.not_eq_true]

def nextTarget (p : Position) (m : Ply) : Option Square :=
  match p.board m.src with
  | some pc =>
    if pc.kind = .pawn ∧ IsPawnDoubleAdvance p.board pc.color m.src m.dst then
      match pc.color with
      | .white => some ⟨m.src.file, 2⟩
      | .black => some ⟨m.src.file, 5⟩
    else none
  | none => none

@[simp] theorem nextTarget_eq (p : Position) (m : Ply) :
    nextTarget p m = nextEnPassantTarget p m := by
  unfold nextTarget nextEnPassantTarget
  cases p.board m.src <;> simp only
  split_ifs <;> rfl

def reset (p : Position) (m : Ply) : Bool :=
  (p.board m.src).any (fun pc ↦ decide (pc.kind = .pawn)) || (p.board m.dst).isSome

@[simp] theorem reset_iff (p : Position) (m : Ply) : reset p m = true ↔ Resets p m := by
  simp [reset, Resets, IsCapture, IsEnPassant, Option.any_eq_true, Option.isSome_iff_ne_none]
  grind

def play (p : Position) (m : Ply) : Position :=
  ⟨afterBoard p m, p.turn.other, nextCastlingRights p m, nextTarget p m,
    if reset p m then 0 else p.halfmoveClock + 1⟩

@[simp] theorem play_eq (p : Position) (m : Ply) : play p m = applyPly p m := by
  unfold play applyPly
  simp only [afterBoard_eq, nextTarget_eq]
  have eq := reset_iff p m
  unfold Resets at eq
  split_ifs with h k
  · rfl
  · exact (k (eq.mp h)).elim
  · exact (h (eq.mpr (by assumption))).elim
  · rfl

def requests (pc : Piece) (y : Square) : List (Option PieceKind) :=
  if promotes pc y then [some .queen, some .rook, some .bishop, some .knight] else [none]

theorem request_mem {pc : Piece} {m : Ply} (h : ValidPromotion pc m) :
    m.promotion ∈ requests pc m.dst := by
  have h' := (promotion_iff pc m).mpr h
  unfold promotionOK at h'
  unfold requests
  split_ifs at h' ⊢
  · obtain ⟨k, eq, ok⟩ := (Option.any_eq_true ..).mp h'
    rw [eq]
    cases k <;> simp_all
  · simp_all

def candidates (p : Position) (x : Square) : List Ply :=
  match p.board x with
  | none => []
  | some pc =>
    if pc.color = p.turn then
      squares.flatMap fun y ↦ (requests pc y).map fun z ↦ ⟨x, y, z⟩
    else []

/-- Complete list. Candidate filters are only an optimization. -/
def moves (p : Position) : List Ply :=
  (squares.flatMap (candidates p)).filter (legal p)

@[simp] theorem mem_moves (p : Position) (m : Ply) : m ∈ moves p ↔ IsLegalPly p m := by
  simp only [moves, List.mem_filter, legal_iff, and_iff_right_iff_imp]
  intro hl
  obtain ⟨pc, hs, ht, _, _, hp, _⟩ := hl.1
  refine List.mem_flatMap.mpr ⟨m.src, mem_squares _, ?_⟩
  simp only [candidates, hs, ht, ite_true]
  exact List.mem_flatMap.mpr ⟨m.dst, mem_squares _,
    List.mem_map.mpr ⟨m.promotion, request_mem hp, rfl⟩⟩

theorem empty_iff (p : Position) : moves p = [] ↔ ¬HasLegalPly p := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp [HasLegalPly]

def mate (p : Position) : Bool :=
  inCheck p.board p.turn && (moves p).isEmpty

@[simp] theorem mate_iff (p : Position) : mate p = true ↔ IsCheckmate p := by
  simp [mate, IsCheckmate, empty_iff]

end Chess.Exec
