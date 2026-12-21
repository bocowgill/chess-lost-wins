module

public import ChessPerfectPlay.Chess5154.Mirror

@[expose] public section

/-!
# Reflection preserves legal moves, including special moves

The rook transfer, king's transit square and castling rights keep their
files. A double pawn step creates the reflected en-passant target.
-/

namespace Chess.Mirror

variable {p : Position} {b : Board} {m : Ply} {v : Piece} {c : Color}
  {x y : Square} {r : CastlingRights}

@[simp] theorem home (c : Color) : kingHome c.other = sq (kingHome c) := by cases c <;> rfl
@[simp] theorem rook (c : Color) (s : CastleSide) :
    rookHome c.other s = sq (rookHome c s) := by cases c <;> cases s <;> rfl
@[simp] theorem kd (c : Color) (s : CastleSide) :
    castleKingDestination c.other s = sq (castleKingDestination c s) := by
  cases c <;> cases s <;> rfl
@[simp] theorem kt (c : Color) (s : CastleSide) :
    castleKingTransit c.other s = sq (castleKingTransit c s) := by
  cases c <;> cases s <;> rfl
@[simp] theorem rt (c : Color) (s : CastleSide) :
    castleRookDestination c.other s = sq (castleRookDestination c s) := by
  cases c <;> cases s <;> rfl
@[simp] theorem has (r : CastlingRights) (c : Color) (s : CastleSide) :
    (rights r).has c.other s = r.has c s := by cases c <;> cases s <;> rfl
@[simp] theorem castle : castleSide? (pc v) (mv m) = castleSide? v m := by simp [castleSide?]
private theorem symmetry {a b : Color} : a.other = b ↔ a = b.other := by
  cases a <;> cases b <;> decide
@[simp] theorem dest : DestinationAllowed (pos p) (mv m) ↔ DestinationAllowed p m := by
  simp only [DestinationAllowed,field,turn,dst,view]
  cases h : p.board m.dst <;> simp [pc,symmetry]
@[simp] theorem captured (m : Ply) :
    enPassantCapturedSquare (mv m) = sq (enPassantCapturedSquare m) := rfl

@[simp] theorem single : IsPawnAdvance (board b) c.other (sq x) (sq y) ↔
    IsPawnAdvance b c x y := by
  unfold IsPawnAdvance
  refine and_congr Iff.rfl (and_congr (by simp) ?_)
  cases c <;> simp only [sr,rank,Color.other] <;> omega

@[simp] theorem double : IsPawnDoubleAdvance (board b) c.other (sq x) (sq y) ↔
    IsPawnDoubleAdvance b c x y := by
  unfold IsPawnDoubleAdvance
  refine and_congr Iff.rfl (and_congr (by simp) (and_congr clear ?_))
  cases c <;> simp only [sr,rank,Color.other,Fin.ext_iff] <;> omega

@[simp] theorem mapkind (a : Option Piece) (c : Color) (k : PieceKind) :
    a.map pc = some ⟨c.other,k⟩ ↔ a = some ⟨c,k⟩ := mapsome a ⟨c,k⟩

@[simp] theorem ep : IsEnPassant (pos p) (pc v) (mv m) ↔ IsEnPassant p v m := by
  simp only [IsEnPassant,kind,src,dst,field,view,captured,color,pawn,
    show (pos p).enPassantTarget = p.enPassantTarget.map sq from rfl,
    mapcell,mapkind,Option.map_eq_none_iff]

@[simp] theorem cap : IsPawnCapture (board b) (pc v) (sq x) (sq y) ↔ IsPawnCapture b v x y := by
  simp only [IsPawnCapture,color,pawn,view]
  cases h : b y <;> simp [pc,symmetry]

@[simp] theorem promoted : ValidPromotion (pc v) (mv m) ↔ ValidPromotion v m := by
  have rev7 (i : BoardIndex) : rank i = 0 ↔ i = 7 := by
    simp only [Fin.ext_iff,rank]
    omega
  have rev0 (i : BoardIndex) : rank i = 7 ↔ i = 0 := by
    simp only [Fin.ext_iff,rank]
    omega
  cases h : v.color <;> simp only [ValidPromotion,color,h,kind,prom,dst,Color.other,sr,rev7,rev0]

@[simp] theorem king_eq (v : Piece) (c : Color) :
    pc v = ⟨c.other,.king⟩ ↔ v = ⟨c,.king⟩ := pc_inj (w := ⟨c,.king⟩)
@[simp] theorem castles : IsCastling (pos p) (pc v) (mv m) ↔ IsCastling p v m := by
  simp only [IsCastling,turn,king_eq,src,dst,field,castling,has,home,kd,kt,
    rook,sq_inj,view,mapkind,clear,attacked]

@[simp] theorem movement : PieceMovement (pos p) (pc v) (mv m) ↔ PieceMovement p v m := by
  cases h : v.kind <;> simp only [PieceMovement,kind,h,src,dst,color,field,
    fd,rd,sf,sr,rank_inj,clear,single,double,cap,ep,castles]

private theorem forward (h : IsPseudoLegal p m) : IsPseudoLegal (pos p) (mv m) := by
  obtain ⟨v,hv,col,ne,hd,pr,move⟩ := h
  exact ⟨pc v,by simp [hv],congrArg Color.other col,mt sq_inj.mp ne,
    dest.mpr hd,promoted.mpr pr,movement.mpr move⟩

@[simp] theorem pseudo : IsPseudoLegal (pos p) (mv m) ↔ IsPseudoLegal p m :=
  ⟨fun h ↦ by simpa using forward h,forward⟩

@[simp] theorem moved : movedPiece (pc v) (mv m) = pc (movedPiece v m) := by
  cases h : m.promotion <;> simp [movedPiece,h,pc]

@[simp] theorem apply : applyBoard (pos p) (mv m) = board (applyBoard p m) := by
  funext s
  obtain ⟨x,rfl⟩ := (show Function.Involutive sq from sq_sq).surjective s
  simp only [applyBoard,field,src,view]
  cases h : p.board m.src with
  | none => simp
  | some v =>
    cases k : castleSide? v m <;> simp only [Option.map_some,dst,sq_inj,
      castle,k,color,rt,rook,ep,captured,view,moved] <;> split_ifs <;> rfl

@[simp] theorem legal : IsLegalPly (pos p) (mv m) ↔ IsLegalPly p m := by
  simp [IsLegalPly]

end Chess.Mirror
