module

public import ChessPerfectPlay.Chess5154.ExtraOption
public import ChessPerfectPlay.Chess5154.Contact

@[expose] public section

/-!
# Geometry for White's second move

All White sliders are on the back rank and there is still a pawn
in front of each file. White's next move reaches at most rank six.
Black's analogous screen also stops a long check of the White king
even if White's move captures one of its blocking men.
-/

namespace Chess.Tempo

def central (x : Square) : Prop := 2 ≤ x.file.val ∧ x.file.val ≤ 5

def near (x : Square) : PieceKind → Prop
  | .pawn => x.rank.val ≤ 3
  | .knight => x.rank.val ≤ 2
  | .king | .rook => x.rank.val = 0
  | .bishop | .queen => x.rank.val = 0 ∧ central x

def far (x : Square) : PieceKind → Prop
  | .pawn => 4 ≤ x.rank.val
  | .knight => 5 ≤ x.rank.val
  | .king | .rook => x.rank.val = 7
  | .bishop | .queen => x.rank.val = 7 ∧ central x

structure NearSide (b : Board) : Prop where
  place : ∀ x k, b x = some ⟨.white,k⟩ → near x k
  barrier : ∀ f, ∃ r : BoardIndex, 1 ≤ r.val ∧ r.val ≤ 3 ∧ b ⟨f,r⟩ ≠ none
  closed : ∀ side, b (castleKingTransit .white side) ≠ none

structure FarSide (b : Board) : Prop where
  place : ∀ x k, b x = some ⟨.black,k⟩ → far x k
  barrier : ∀ f, ∃ r : BoardIndex, 4 ≤ r.val ∧ r.val ≤ 6 ∧ b ⟨f,r⟩ ≠ none

variable {x y : Square} {p q : Position} {m : Ply} {b : Board} {k : PieceKind}

theorem near.low (h : near x k) : x.rank.val ≤ 3 := by
  cases k <;> simp only [near] at h <;> omega

theorem central.diag (h : central x) (eq : fileDistance x y = rankDistance x y) :
    rankDistance x y ≤ 5 := by
  unfold central at h
  rw [←eq]
  unfold fileDistance Nat.dist
  omega

theorem NearSide.noCastle (w : NearSide p.board) (turn : p.turn = .white) :
    ¬IsCastling p ⟨.white,k⟩ m := by
  rintro ⟨side,_,src,_,_,_,clear,_⟩
  rw [src,turn] at clear
  exact w.closed side (clear _ (by
    cases side <;> unfold OnOpenSegment StrictlyBetween <;> decide))

theorem NearSide.vertical (w : NearSide b) (start : x.rank.val = 0)
    (file : x.file = y.file) (line : PathClear b x y) : y.rank.val ≤ 3 := by
  by_contra! high
  obtain ⟨r,lo,hi,block⟩ := w.barrier x.file
  apply block
  apply line
  exact .inl ⟨file,rfl,by show StrictlyBetween x.rank y.rank r; unfold StrictlyBetween; omega⟩

theorem NearSide.range (w : NearSide p.board) (turn : p.turn = .white)
    (on : p.board m.src = some ⟨.white,k⟩) (hm : PieceMovement p ⟨.white,k⟩ m) :
    m.dst.rank.val ≤ 5 ∧ (k = .pawn → m.dst.rank.val ≤ 4) ∧ (k = .king → m.dst.rank.val ≤ 1) := by
  have start := w.place _ _ on
  cases k <;> simp only [PieceMovement] at hm <;>
    simp only [near] at start <;> simp only [reduceCtorEq,false_implies,true_implies,and_true,true_and]
  · have range := (hm.resolve_right (w.noCastle turn)).2
    unfold rankDistance Nat.dist at range
    omega
  · rcases hm with ⟨file|rank|diag,clear⟩
    · exact (w.vertical start.1 file clear).trans (by decide)
    · have same := congrArg Fin.val rank
      omega
    have h := central.diag start.2 diag
    unfold rankDistance Nat.dist at h
    omega
  · rcases hm with ⟨file|rank,clear⟩
    · exact (w.vertical start file clear).trans (by decide)
    have same := congrArg Fin.val rank
    omega
  · have h := central.diag start.2 hm.1
    unfold rankDistance Nat.dist at h
    omega
  · unfold rankDistance Nat.dist at hm
    omega
  · simp only [IsPawnAdvance,IsPawnDoubleAdvance,IsPawnCapture,IsEnPassant,PawnAttacks] at hm
    rcases hm with ⟨_,_,_⟩ | ⟨_,_,_,_,hd⟩ | ⟨⟨_,_⟩,_⟩ | ⟨_,⟨_,_⟩,_⟩ <;>
      first | omega | (simp only [Fin.ext_iff] at hd; omega)

theorem NearSide.ordinary (w : NearSide p.board) (turn : p.turn = .white)
    (on : p.board m.src = some ⟨.white,k⟩) (hm : PieceMovement p ⟨.white,k⟩ m) :
    castleSide? ⟨.white,k⟩ m = none := by
  have dis : k = .king → m.src = kingHome .white →
      ∀ side, m.dst ≠ castleKingDestination .white side := by
    rintro rfl hs side dst
    have h := (show (_ ∧ _) ∨ _ from hm).resolve_right (w.noCastle turn)
    have lo := h.1
    rw [hs,dst] at lo
    cases side <;> contradiction
  unfold castleSide?
  split_ifs <;> first | rfl | (exfalso; simp only [ne_eq,not_not] at *; grind)

theorem FarSide.vertical (w : FarSide b) (start : x.rank.val = 7) (lo : y.rank.val ≤ 1)
    (file : x.file = y.file) (line : PathClear b x y) : False := by
  obtain ⟨r,h1,h2,block⟩ := w.barrier x.file
  apply block
  apply line
  exact .inl ⟨file,rfl,by show StrictlyBetween x.rank y.rank r; unfold StrictlyBetween; omega⟩

theorem FarSide.clear (w : FarSide b) (lo : y.rank.val ≤ 1) : ¬IsAttackedBy b .black y := by
  rintro ⟨s,⟨c,l⟩,on,col,hit⟩
  change c = .black at col
  subst c
  have start := w.place _ _ on
  cases l <;> simp only [PieceAttacks,PawnAttacks] at hit <;> simp only [far] at start
  · unfold rankDistance Nat.dist at hit
    omega
  · rcases hit with ⟨_,(file|rank|diag),line⟩
    · exact w.vertical start.1 lo file line
    · have same := congrArg Fin.val rank
      omega
    have h := central.diag start.2 diag
    unfold rankDistance Nat.dist at h
    omega
  · rcases hit with ⟨_,(file|rank),line⟩
    · exact w.vertical start lo file line
    have same := congrArg Fin.val rank
    omega
  · have h := central.diag start.2 hit.2.1
    unfold rankDistance Nat.dist at h
    omega
  · unfold rankDistance Nat.dist at hit
    omega
  · omega

end Chess.Tempo
