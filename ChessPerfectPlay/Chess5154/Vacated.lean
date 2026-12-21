module

public import ChessPerfectPlay.Chess5154.WaitingSide
public import ChessPerfectPlay.Chess5154.Roster

@[expose] public section

/-!
# Reading a move from its two friendly armies

The opponent's arrangement need not be known. We compare only
squares which contain men of the moving color. Castling and promotion
are included. Nothing here assumes a legal continuation from the root.
-/

namespace Chess.Rejoin

open Cover

def Own (c : Color) (b d : Board) :=
  ∀ s v, v.color = c → (b s = some v ↔ d s = some v)

def Plain (p : Position) (m : Ply) :=
  ∀ v, p.board m.src = some v → castleSide? v m = none

def Passant (p : Position) (m : Ply) :=
  ∃ v, p.board m.src = some v ∧ IsEnPassant p v m

variable {c : Color} {p q : Position} {m n : Ply} {s : Square} {v w : Piece} {d u : Board}

theorem Own.symm (h : Own c d u) : Own c u d := fun s v col ↦ (h s v col).symm

theorem vacant (leg : IsLegalPly p m) : applyBoard p m m.src = none := by
  obtain ⟨_,on,_,ne,_⟩ := leg.1
  simp [applyBoard,on,ne]

theorem allowed (leg : IsLegalPly p m) (on : p.board m.dst = some v) :
    v.color = p.turn.other ∧ v.kind ≠ .king := by
  obtain ⟨_,_,_,_,ok,_⟩ := leg.1
  rwa [DestinationAllowed,on] at ok

theorem friendly (leg : IsLegalPly p m) (on : p.board s = some v) (col : v.color = p.turn) :
    s ≠ m.dst := by
  rintro rfl
  exact apart p.turn ((allowed leg on).1.symm.trans col)

theorem remains (leg : IsLegalPly p m) (on : p.board s = some v)
    (col : v.color = p.turn) (atSource : s ≠ m.src) (noRook : v.kind ≠ .rook ∨ Plain p m) :
    applyBoard p m s = some v := by
  obtain ⟨w,src,turn,_,_,_,shape⟩ := leg.1
  have dest := friendly leg on col
  simp only [applyBoard,src,ite_eq_right dest,ite_eq_right atSource]
  cases h : castleSide? w m with
  | some side =>
    have nonrook := noRook.resolve_right (fun plain ↦ by rw [plain w src] at h; cases h)
    have empty := History.rook_target_empty h shape
    have pc := (Progress.castle_info h shape).2.2.2.1
    have a : s ≠ castleRookDestination w.color side := fun eq ↦ by
      rw [eq,empty] at on; cases on
    have b : s ≠ rookHome w.color side := fun eq ↦ by
      rw [eq,pc] at on; cases Option.some.inj on; exact nonrook rfl
    simp [a,b,on]
  | none =>
    simp only
    split
    · rename_i ep
      rw [ep.2,ep.1.2.2.2.2] at on
      cases Option.some.inj on
      exact (apart _ (col.trans turn.symm)).elim
    exact on

theorem no_gain (leg : IsLegalPly p m) (on : applyBoard p m s = some v)
    (off : v.color ≠ p.turn) : p.board s = some v := by
  obtain ⟨w,src,col,_⟩ := leg.1
  have a : movedPiece w m ≠ v := by
    rintro rfl
    exact off ((moved_color _ _).trans col)
  have b : Piece.mk w.color .rook ≠ v := by rintro rfl; exact off col
  cases k : castleSide? w m <;> simp only [applyBoard,src,k] at on <;>
    split_ifs at on <;> first | exact on |
      exact (a (Option.some.inj on)).elim | exact (b (Option.some.inj on)).elim

theorem no_loss (leg : IsLegalPly p m) (no : ¬IsCapture p m)
    (off : c ≠ p.turn) : Own c p.board (applyBoard p m) := by
  intro s v col
  refine ⟨?_,fun yes ↦ no_gain leg yes (col.trans_ne off)⟩
  intro on
  obtain ⟨w,src,turn,_,_,_,step⟩ := leg.1
  have dst : s ≠ m.dst := by
    rintro rfl
    exact no (.inl (by rw [on]; simp))
  have start : s ≠ m.src := by
    rintro rfl
    cases Option.some.inj (src.symm.trans on)
    exact off (col.symm.trans turn)
  simp only [applyBoard,src,ite_eq_right dst,ite_eq_right start]
  cases k : castleSide? w m with
  | none =>
    have free : ¬IsEnPassant p w m := fun ep ↦ no (.inr ⟨_,src,ep⟩)
    simp [free,on]
  | some side =>
    have a : s ≠ castleRookDestination w.color side := by
      intro eq
      rw [eq,History.rook_target_empty k step] at on; cases on
    have b : s ≠ rookHome w.color side := by
      intro eq
      rw [eq,(Progress.castle_info k step).2.2.2.1] at on
      cases Option.some.inj on; exact off (col.symm.trans turn)
    simp [a,b,on]

theorem arrival (leg : IsLegalPly p m) (on : applyBoard p m s = some v)
    (new : p.board s ≠ some v) (regular : v.kind ≠ .rook ∨ Plain p m) : s = m.dst := by
  by_contra ne
  apply new
  rcases regular with nr | plain
  · exact outside leg.1 ne nr on
  obtain ⟨w,src,_⟩ := leg.1
  simp only [applyBoard,src,ite_eq_right ne,plain _ src] at on
  split_ifs at on
  exact on

end Chess.Rejoin
