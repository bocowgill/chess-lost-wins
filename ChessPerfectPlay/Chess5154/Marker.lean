module

public import ChessPerfectPlay.Chess5154.EarlyFrame

@[expose] public section

/-!
# Comparing two positions separated by one pawn step

Both games are shown with the same colors. In p the black pawn
is still at home, in q it has made a single advance. The actual
split game is the color reflection of q.
-/

namespace Chess.Tempo

def backSq (f : BoardIndex) : Square := ⟨f,6⟩
def midSq (f : BoardIndex) : Square := ⟨f,5⟩
def endSq (f : BoardIndex) : Square := ⟨f,4⟩
def second (f : BoardIndex) : Ply := ⟨midSq f,endSq f,none⟩
def blackPawn : Piece := ⟨.black,.pawn⟩

structure Marker (f : BoardIndex) (p q : Position) : Prop where
  back : p.board (backSq f) = some blackPawn
  gap : p.board (midSq f) = none
  empty : q.board (backSq f) = none
  advanced : q.board (midSq f) = some blackPawn
  agree : ∀ s, s ≠ backSq f → s ≠ midSq f → p.board s = q.board s
  turn : p.turn = q.turn
  rights : p.castlingRights = q.castlingRights

structure Early (f : BoardIndex) (p q : Position) : Prop extends Marker f p q where
  white : q.turn = .white
  home : NearSide q.board
  away : FarSide p.board
  leftEP : ∀ t, p.enPassantTarget = some t → t.rank.val = 5
  rightEP : ∀ t, q.enPassantTarget = some t → t.rank.val = 5

variable {f : BoardIndex} {p q : Position} {m : Ply} {k : PieceKind} {s : Square}

theorem Marker.low (h : Marker f p q) (le : s.rank.val ≤ 4) :
    p.board s = q.board s := by
  apply h.agree
  · intro eq
    rw [eq] at le
    contradiction
  intro eq
  rw [eq] at le
  contradiction

theorem Marker.white (h : Marker f p q) (on : p.board s = some ⟨.white,k⟩) :
    q.board s = some ⟨.white,k⟩ := by
  by_cases eq : s = backSq f
  · rw [eq,h.back] at on
    cases on
  by_cases eq' : s = midSq f
  · rw [eq',h.gap] at on
    contradiction
  rwa [←h.agree s eq eq']

theorem Marker.clear (h : Marker f p q)
    (a : m.src.rank.val ≤ 3) (b : m.dst.rank.val ≤ 5)
    (free : PathClear q.board m.src m.dst) : PathClear p.board m.src m.dst := by
  intro x hx
  have lo : x.rank.val ≤ 4 := by
    rcases hx with ⟨_,_,inside⟩ | ⟨_,eq,_⟩ | ⟨_,_,_,inside⟩
    · unfold StrictlyBetween at inside
      omega
    · rw [eq]; omega
    unfold StrictlyBetween at inside
    omega
  rw [h.low lo]
  exact free x hx

theorem Marker.dest (h : Marker f p q)
    (lo : m.dst.rank.val ≤ 5) (allow : DestinationAllowed q m) :
    DestinationAllowed p m := by
  by_cases mid : m.dst = midSq f
  · simp [DestinationAllowed,mid,h.gap]
  have neq : m.dst ≠ backSq f := by intro eq; rw [eq] at lo; contradiction
  simpa only [DestinationAllowed,h.agree _ neq mid,h.turn] using allow

theorem Early.move (h : Early f p q) (on : q.board m.src = some ⟨.white,k⟩)
    (hm : PieceMovement q ⟨.white,k⟩ m) : PieceMovement p ⟨.white,k⟩ m := by
  have low := (h.home.place _ _ on).low
  obtain ⟨bound,pawn,_⟩ := h.home.range h.white on hm
  have clear := h.toMarker.clear (m := m) low bound
  cases k <;> simp only [PieceMovement] at hm ⊢
  · exact .inl (hm.resolve_right (h.home.noCastle h.white))
  · exact ⟨hm.1,clear hm.2⟩
  · exact ⟨hm.1,clear hm.2⟩
  · exact ⟨hm.1,clear hm.2⟩
  · exact hm
  · have bd := pawn rfl
    have eq := h.toMarker.low bd
    rcases hm with ⟨file,empty,rank⟩ | ⟨file,empty,free,rank⟩ |
      ⟨hit,captured⟩ | ⟨_,_,ep,_⟩
    · exact .inl ⟨file,eq.trans empty,rank⟩
    · exact .inr (.inl ⟨file,eq.trans empty,clear free,rank⟩)
    · apply Or.inr; apply Or.inr; apply Or.inl
      exact ⟨hit,by rw [eq]; exact captured⟩
    have := h.rightEP _ ep
    omega

theorem ordinary_board {u : Position} {v : Piece} {a : Ply}
    (src : u.board a.src = some v) (no : a.promotion = none)
    (castle : castleSide? v a = none) (ep : ¬IsEnPassant u v a) :
    applyBoard u a =
      fun s ↦ if s = a.dst then some v else if s = a.src then none else u.board s := by
  funext x
  simp [applyBoard,src,no,movedPiece,castle,ep]

theorem FarSide.update (h : FarSide p.board) (lo : m.src.rank.val ≤ 3)
    (board : applyBoard p m =
      fun s ↦ if s = m.dst then some ⟨.white,k⟩ else if s = m.src then none else p.board s) :
    FarSide (applyBoard p m) := by
  constructor
  · intro x l on
    simp only [board] at on
    split_ifs at on <;> first | exact h.place _ _ on | cases on
  intro a
  obtain ⟨r,lower,upper,v⟩ := h.barrier a
  refine ⟨r,lower,upper,?_⟩
  have ne : Square.mk a r ≠ m.src := by
    intro eq
    rw [←eq] at lo
    change r.val ≤ 3 at lo
    omega
  simp only [board]
  split_ifs <;> first | exact v | simp

end Chess.Tempo
