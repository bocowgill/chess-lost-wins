module

public import ChessPerfectPlay.Chess5154.Score

@[expose] public section

/-!
# Rank reflection and color exchange

Only the ranks reverse. Files must stay fixed for the ordinary castling
rules. Symmetry changes the side to move. It does not supply a free pass.
-/

namespace Chess.Mirror

def rank (i : BoardIndex) : BoardIndex := ⟨7 - i.val,by omega⟩
def sq (x : Square) : Square := ⟨x.file,rank x.rank⟩
def pc (v : Piece) : Piece := ⟨v.color.other,v.kind⟩
def board (b : Board) : Board := fun x ↦ (b (sq x)).map pc
def rights (r : CastlingRights) : CastlingRights :=
  ⟨r.blackKingside,r.blackQueenside,r.whiteKingside,r.whiteQueenside⟩
def mv (m : Ply) : Ply := ⟨sq m.src,sq m.dst,m.promotion⟩
def pos (p : Position) : Position :=
  ⟨board p.board,p.turn.other,rights p.castlingRights,p.enPassantTarget.map sq,p.halfmoveClock⟩

variable {p : Position} {b : Board} {m : Ply} {v : Piece} {c : Color}
  {x y z : Square} {r : CastlingRights}

@[simp] theorem rank_rank (i : BoardIndex) : rank (rank i) = i := by
  apply Fin.ext
  change 7 - (7 - i.val) = i.val
  omega

@[simp] theorem sq_sq (x : Square) : sq (sq x) = x := by simp [sq]
@[simp] theorem pc_pc (v : Piece) : pc (pc v) = v := by simp [pc]
@[simp] theorem mv_mv (m : Ply) : mv (mv m) = m := by simp [mv]
@[simp] theorem rights_rights (r : CastlingRights) : rights (rights r) = r := rfl
@[simp] theorem view (b : Board) (x : Square) : board b (sq x) = (b x).map pc := by
  simp [board]
@[simp] theorem board_board (b : Board) : board (board b) = b := by
  funext x
  change (board b (sq x)).map pc = _
  rw [view]
  cases b x <;> simp
@[simp] theorem pos_pos (p : Position) : pos (pos p) = p := by
  have eps : (p.enPassantTarget.map sq).map sq = p.enPassantTarget := by
    cases p.enPassantTarget <;> simp
  simp only [pos,board_board,rights_rights,eps,Color.other_other]

@[simp] theorem sq_inj : sq x = sq y ↔ x = y := (show Function.Involutive sq from sq_sq).injective.eq_iff
@[simp] theorem pc_inj {w : Piece} : pc v = pc w ↔ v = w :=
  (show Function.Involutive pc from pc_pc).injective.eq_iff
@[simp] theorem col_inj {e : Color} : c.other = e.other ↔ c = e :=
  (show Function.Involutive Color.other from Color.other_other).injective.eq_iff

@[simp] theorem src (m : Ply) : (mv m).src = sq m.src := rfl
@[simp] theorem dst (m : Ply) : (mv m).dst = sq m.dst := rfl
@[simp] theorem prom (m : Ply) : (mv m).promotion = m.promotion := rfl
@[simp] theorem kind (v : Piece) : (pc v).kind = v.kind := rfl
@[simp] theorem color (v : Piece) : (pc v).color = v.color.other := rfl
@[simp] theorem turn (p : Position) : (pos p).turn = p.turn.other := rfl
@[simp] theorem field (p : Position) : (pos p).board = board p.board := rfl
@[simp] theorem castling (p : Position) : (pos p).castlingRights = rights p.castlingRights := rfl
@[simp] theorem clock (p : Position) : (pos p).halfmoveClock = p.halfmoveClock := rfl

@[simp] theorem mapsome (a : Option Piece) (v : Piece) :
    a.map pc = some (pc v) ↔ a = some v := by cases a <;> simp
@[simp] theorem mapcell (a : Option Square) (x : Square) :
    a.map sq = some (sq x) ↔ a = some x := by cases a <;> simp

@[simp] theorem fd (x y : Square) : fileDistance (sq x) (sq y) = fileDistance x y := rfl
@[simp] theorem rd (x y : Square) : rankDistance (sq x) (sq y) = rankDistance x y := by
  simp only [rankDistance,sq,rank,Nat.dist]
  omega

@[simp] theorem sf (x : Square) : (sq x).file = x.file := rfl
@[simp] theorem sr (x : Square) : (sq x).rank = rank x.rank := rfl
@[simp] theorem rank_inj {i j : BoardIndex} : rank i = rank j ↔ i = j :=
  (show Function.Involutive rank from rank_rank).injective.eq_iff
@[simp] theorem middle {i j k : BoardIndex} :
    StrictlyBetween (rank i) (rank j) (rank k) ↔ StrictlyBetween i j k := by
  change StrictlyBetween (7 - i.val) (7 - j.val) (7 - k.val) ↔ _
  unfold StrictlyBetween
  omega

@[simp] theorem segment : OnOpenSegment (sq x) (sq y) (sq z) ↔ OnOpenSegment x y z := by
  simp [OnOpenSegment]

@[simp] theorem clear : PathClear (board b) (sq x) (sq y) ↔ PathClear b x y := by
  constructor
  · intro h z hz
    have := h (sq z) (segment.mpr hz)
    simpa using this
  · intro h z hz
    have eq := h (sq z) (segment.mp (by simpa using hz))
    simp [board,eq]

@[simp] theorem pawn : PawnAttacks c.other (sq x) (sq y) ↔ PawnAttacks c x y := by
  cases c <;> simp only [PawnAttacks,fd,Color.other,sr,rank] <;> omega

@[simp] theorem attack : PieceAttacks (board b) (pc v) (sq x) (sq y) ↔
    PieceAttacks b v x y := by
  unfold PieceAttacks
  cases h : v.kind <;> simp [h]

private theorem inside (h : IsAttackedBy b c x) : IsAttackedBy (board b) c.other (sq x) := by
  obtain ⟨s,a,hs,hc,ha⟩ := h
  exact ⟨sq s,pc a,by simp [hs],congrArg Color.other hc,attack.mpr ha⟩

@[simp] theorem attacked : IsAttackedBy (board b) c.other (sq x) ↔ IsAttackedBy b c x :=
  ⟨fun h ↦ by simpa using inside h,inside⟩

private theorem checked (h : InCheck b c) : InCheck (board b) c.other := by
  obtain ⟨s,hs,check⟩ := h
  exact ⟨sq s,by simp [hs,pc],inside check⟩

@[simp] theorem inCheck : InCheck (board b) c.other ↔ InCheck b c :=
  ⟨fun h ↦ by simpa using checked h,checked⟩

end Chess.Mirror
