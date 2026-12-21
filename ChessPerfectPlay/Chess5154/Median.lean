module

public import ChessPerfectPlay.Chess5154.Tandem

@[expose] public section

/-!
# Geometry of a symmetric board with each color on its own side

A clear file cannot connect a distant slider to the enemy king.
Either the reflected slider or the reflected king intervenes. Hence
a newly opened long-range check can be traced along a diagonal.
-/

namespace Chess.Median

open Mirror

def Low (x : Square) : Prop := x.rank.val ≤ 3

structure Balanced (b : Board) : Prop where
  reflect : board b = b
  side : ∀ x v, b x = some v → (v.color = .white ↔ Low x)

variable {z k u : Square} {v : Piece} {a b : Board} {c : Color}

@[simp] theorem low_flip : Low (sq z) ↔ ¬Low z := by
  unfold Low
  simp only [sr,rank]
  omega

theorem apart (lhs : Low z) (rhs : Low k) : z ≠ sq k := fun e ↦ low_flip.mp (e ▸ lhs) rhs

theorem Balanced.turn (h : Balanced b) (on : b z = some v) :
    b (sq z) = some (pc v) := by
  have key := view b z
  rw [h.reflect,on] at key
  exact key

theorem Balanced.initial : Balanced initialBoard := by
  refine ⟨congrArg Position.board start,?_⟩
  intro x v on
  obtain ⟨f,r⟩ := x
  fin_cases r <;> simp [initialBoard,Low] at on ⊢ <;> cases on <;> first | rfl | simp [initialBackRankPiece]

/-- If a distant man can reach the opposite king along a clear
line, it is not moving along a file. -/
theorem Balanced.column (h : Balanced b) (on : b z = some v)
    (king : b k = some ⟨c,.king⟩) (col : v.color = c.other) (other : v.kind ≠ .king)
    (clear : PathClear b z k) : z.file ≠ k.file := by
  intro file
  have mz := h.turn on
  have mk := h.turn king
  have openZ : ¬StrictlyBetween z.rank.val k.rank.val (7-z.rank.val) := by
    intro inside
    have e := clear (sq z) (.inl ⟨file,rfl,inside⟩)
    rw [e] at mz; contradiction
  have openK : ¬StrictlyBetween z.rank.val k.rank.val (7-k.rank.val) := by
    intro inside
    have e := clear (sq k) (.inl ⟨file,file.symm,inside⟩)
    rw [e] at mk; contradiction
  have sides := h.side z _ on
  have whereK := h.side k _ king
  rw [col] at sides
  unfold StrictlyBetween at openK openZ
  have eq : sq z = k := by
    have ext (a b : Square) (ef : a.file = b.file) (er : a.rank = b.rank) : a = b := by
      cases a; cases b; congr
    refine ext _ _ file ?_
    apply Fin.ext
    change 7 - z.rank.val = k.rank.val
    cases c <;> simp [Color.other,Low] at sides whereK <;> omega
  rw [eq,king] at mz
  exact other (congrArg Piece.kind (Option.some.inj mz).symm)

theorem Balanced.row (h : Balanced b) (on : b z = some v)
    (king : b k = some ⟨c,.king⟩) (col : v.color = c.other) : z.rank ≠ k.rank := by
  intro eq
  have sides := h.side z _ on
  have whereK := h.side k _ king
  rw [col] at sides
  unfold Low at sides whereK
  rw [eq] at sides
  cases c <;> simp [Color.other] at sides whereK <;> omega

def Slider (v : Piece) := v.kind = .queen ∨ v.kind = .bishop ∨ v.kind = .rook

theorem opening (diff : ∀ s, s ≠ u → b s = none → a s = none)
    (new : PieceAttacks b v z k) (old : ¬PieceAttacks a v z k) :
    Slider v ∧ PathClear b z k ∧ OnOpenSegment z k u := by
  have openPath (yes : PathClear b z k) (no : ¬PathClear a z k) : OnOpenSegment z k u := by
    by_contra bad
    exact no fun x between ↦ diff x (by rintro rfl; contradiction) (yes x between)
  unfold Slider
  cases kind : v.kind <;> simp only [PieceAttacks,kind] at new old ⊢
  · exact (old new).elim
  · exact ⟨.inl trivial,new.2.2,openPath new.2.2 (fun c ↦ old ⟨new.1,new.2.1,c⟩)⟩
  · exact ⟨.inr (.inr trivial),new.2.2,openPath new.2.2 (fun c ↦ old ⟨new.1,new.2.1,c⟩)⟩
  · exact ⟨.inr (.inl trivial),new.2.2,openPath new.2.2 (fun c ↦ old ⟨new.1,new.2.1,c⟩)⟩
  · exact (old new).elim
  exact (old new).elim

theorem Balanced.diagonal (h : Balanced b) (on : b z = some v)
    (king : b k = some ⟨c,.king⟩) (col : v.color = c.other)
    (diff : ∀ s, s ≠ u → b s = none → a s = none)
    (new : PieceAttacks b v z k) (old : ¬PieceAttacks a v z k) :
    (v.kind = .queen ∨ v.kind = .bishop) ∧
    fileDistance z u = rankDistance z u ∧ fileDistance k u = rankDistance k u ∧
    StrictlyBetween z.rank.val k.rank.val u.rank.val := by
  obtain ⟨slide,clear,shut⟩ := opening diff new old
  have nonKing : v.kind ≠ .king := by
    rcases slide with q | q | q <;> rw [q] <;> decide
  have vertical := h.column on king col nonKing clear
  have horiz := h.row on king col
  have sl : v.kind = .queen ∨ v.kind = .bishop := by
    rcases slide with q | q | q
    · exact .inl q
    · exact .inr q
    simp only [PieceAttacks,q] at new
    exact (new.2.1.elim vertical horiz).elim
  rcases shut with ⟨f,_⟩ | ⟨r,_⟩ | ⟨diag,eq,ff,rr⟩
  · contradiction
  · contradiction
  refine ⟨sl,eq,?_,rr⟩
  unfold StrictlyBetween at ff rr
  unfold fileDistance rankDistance Nat.dist at diag eq ⊢
  omega

end Chess.Median
