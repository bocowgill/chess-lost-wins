module

public import ChessPerfectPlay.Chess5154.Silver

@[expose] public section

/-!
# Agreement inside a rectangle and a sealed edge
-/

namespace Chess.Small.Silver

def a8 : Square := ⟨0,7⟩
def b8 : Square := ⟨1,7⟩
def c8 : Square := ⟨2,7⟩
def d8 : Square := ⟨3,7⟩
def e7 : Square := ⟨4,6⟩
def f7 : Square := ⟨5,6⟩
def c4 : Square := ⟨2,3⟩
def b7 : Square := ⟨1,6⟩
def b6 : Square := ⟨1,5⟩
def c7 : Square := ⟨2,6⟩
def c6 : Square := ⟨2,5⟩
def a5 : Square := ⟨0,4⟩
def b5 : Square := ⟨1,4⟩

def bb : Piece := ⟨.black,.bishop⟩
def wn : Piece := ⟨.white,.knight⟩

/-- Freedom off the small board. Extra white pieces may be any
nonking. Extra black pawns and knights cannot interfere in files a–c.
The bishops on the eighth rank are handled with their actual rays. -/
def spare (x : Square) (v : Piece) :=
  v.kind ≠ .king ∧ (v.color = .white ∨
    (v.kind = .bishop ∧ (x = a8 ∨ x = b8)) ∨
    (v.kind = .pawn ∧ (4 ≤ x.file.val ∨ x.rank.val ≤ 2)) ∨
    (v.kind = .knight ∧ 5 ≤ x.file.val))

instance (x : Square) (v : Piece) : Decidable (spare x v) := by
  unfold spare; infer_instance

structure Edge (b : Board) : Prop where
  left : b a8 = some bb
  right : b b8 = some bb
  near : b e7 = some wn
  far : b f7 = some wn
  extra : ∀ x, ¬ box.on x → ∀ v, b x = some v → spare x v

def Same (a b : Board) := ∀ x, box.on x → b x = a x

structure Frame (q p : Position) : Prop where
  eq : Same q.board p.board
  rim : Edge p.board
  clear : ∀ x, ¬box.on x → q.board x = none
  turn : p.turn = q.turn
  ep : p.enPassantTarget = none
  off : q.enPassantTarget = none

variable {a b b' : Board} {q p : Position} {x y z : Square} {m : Ply} {v : Piece}

theorem Edge.copy (e : Edge b) (h : ∀ x, ¬box.on x → b' x = b x) : Edge b' :=
  ⟨(h _ (by decide : ¬box.on a8)).trans e.left,
   (h _ (by decide : ¬box.on b8)).trans e.right,
   (h _ (by decide : ¬box.on e7)).trans e.near,
   (h _ (by decide : ¬box.on f7)).trans e.far,
   fun s o v hs ↦ e.extra _ o v ((h _ o).symm.trans hs)⟩

theorem Same.clear (h : Same a b) (hx : box.on x) (hy : box.on y) :
    PathClear b x y ↔ PathClear a x y := by
  unfold PathClear
  exact forall_congr' fun _ ↦ forall_congr' fun s ↦ by rw [h _ (Rect.segment hx hy s)]

theorem Same.attack (h : Same a b) (hx : box.on x) (hy : box.on y) :
    PieceAttacks b v x y ↔ PieceAttacks a v x y := by
  cases kind : v.kind <;> simp only [PieceAttacks,kind,h.clear hx hy]

theorem Same.motion (h : Same a b) (hx : box.on m.src) (hy : box.on m.dst) :
    Motion {p with board := b} v m ↔ Motion {q with board := a} v m := by
  simp only [Motion,IsPawnAdvance,IsPawnCapture,h _ hy,h.attack hx hy]

theorem Frame.toFull (f : Frame q p) {d : Color} (hit : InCheck q.board d) :
    InCheck p.board d := by
  have inside (x) (v) (eq : q.board x = some v) : box.on x := by
    by_contra no
    rw [f.clear x no] at eq
    contradiction
  obtain ⟨k,king,a,v,src,c,atk⟩ := hit
  have hk := inside k _ king
  have ha := inside a _ src
  exact ⟨k,(f.eq _ hk).trans king,a,v,(f.eq _ ha).trans src,c,(f.eq.attack ha hk).mpr atk⟩

theorem noHome (inside : box.on m.src) (c : Color) : m.src ≠ kingHome c := by
  intro e
  rw [e] at inside
  cases c <;> revert inside <;> decide

theorem effect (src : p.board m.src = some v) (home : m.src ≠ kingHome v.color)
    (ep : p.enPassantTarget = none) :
    applyBoard p m = fun s ↦ if s = m.dst then some (movedPiece v m)
      else if s = m.src then none else p.board s := by
  simp [applyBoard,src,castleSide?,home,IsEnPassant,ep]

theorem Frame.after (f : Frame q p) (x : box.on m.src) (y : box.on m.dst)
    (src : q.board m.src = some v)
    (single : v.kind = .pawn → ¬IsPawnDoubleAdvance q.board v.color m.src m.dst) :
    Frame (applyPly q m) (applyPly p m) := by
  have on : p.board m.src = some v := (f.eq _ x).trans src
  have h₁ := effect on (noHome x _) f.ep
  have h₂ := effect src (noHome x _) f.off
  have out (s : Square) (o : ¬box.on s) : s ≠ m.src ∧ s ≠ m.dst :=
    ⟨fun he ↦ o (he.symm ▸ x),fun he ↦ o (he.symm ▸ y)⟩
  have same : IsPawnDoubleAdvance p.board v.color m.src m.dst ↔
      IsPawnDoubleAdvance q.board v.color m.src m.dst := by
    simp only [IsPawnDoubleAdvance,f.eq _ y,f.eq.clear x y]
  have none : ¬ (v.kind = .pawn ∧ IsPawnDoubleAdvance q.board v.color m.src m.dst) :=
    fun a ↦ single a.1 a.2
  constructor
  · intro s i
    change applyBoard p m s = applyBoard q m s
    rw [h₁,h₂]
    simp only [f.eq s i]
  · apply f.rim.copy
    intro s o
    change applyBoard p m s = _
    simp only [h₁,ite_eq_right (out _ o).2,ite_eq_right (out _ o).1]
  · intro s o
    change applyBoard q m s = _
    simp only [h₂,ite_eq_right (out _ o).2,ite_eq_right (out _ o).1,f.clear _ o]
  · exact congrArg Color.other f.turn
  · change nextEnPassantTarget p m = _
    simp only [nextEnPassantTarget,on,same,ite_eq_right none]
  · change nextEnPassantTarget q m = _
    simp only [nextEnPassantTarget,src,ite_eq_right none]

end Chess.Small.Silver
