module

public import ChessPerfectPlay.Chess5154.SilverCheck
public import ChessPerfectPlay.Chess5154.MirrorPlay

@[expose] public section

/-!
# A projection that deletes arbitrary pawns and knights beyond the fourth file
-/

namespace Chess.Small.Wing

def sector : Rect := ⟨0,3,0,7⟩
def In (x : Square) := x.file.val ≤ 3
def Deep (x : Square) := x.file.val ≤ 2
def Minor (s : Square) (v : Piece) :=
  v.kind = .pawn ∨ (v.kind = .knight ∧ 5 ≤ s.file.val)

instance (s : Square) : Decidable (In s) := by unfold In; infer_instance
instance (s : Square) : Decidable (Deep s) := by unfold Deep; infer_instance
instance (s : Square) (v : Piece) : Decidable (Minor s v) := by
  unfold Minor; infer_instance

def Reserve (b : Board) := ∀ s, ¬In s → ∀ v, b s = some v → Minor s v
def Same (a b : Board) := ∀ s, In s → b s = a s

/-- A canonical board and an arbitrary completion. Historical flags
are irrelevant except for a possible capture on an internal square. -/
structure Display (q p : Position) : Prop where
  same : Same q.board p.board
  clear : ∀ s, ¬In s → q.board s = none
  outside : Reserve p.board
  turn : p.turn = q.turn
  quiet : ∀ s, In s → p.enPassantTarget ≠ some s
  off : q.enPassantTarget = none

variable {q p : Position} {a b : Board} {x y z : Square} {v : Piece} {m : Ply} {d : Color}

theorem ins : In x ↔ sector.on x := by simp [sector,In,Rect.on]; omega

theorem Deep.interior (h : Deep x) : In x := h.trans (by decide : 2 ≤ 3)

theorem convex (hx : In x) (hy : In y) (step : OnOpenSegment x y z) : In z :=
  ins.mpr (Rect.segment (ins.mp hx) (ins.mp hy) step)

theorem Deep.between (hx : Deep x) (hy : Deep y) (h : OnOpenSegment x y z) : Deep z := by
  simp only [Deep,OnOpenSegment,StrictlyBetween,Fin.ext_iff] at *
  grind

theorem noHome (i : In x) (c : Color) : x ≠ kingHome c := by
  rintro rfl
  cases c <;> revert i <;> decide

theorem Minor.notKing (h : Minor x v) : v.kind ≠ .king := by
  rcases h with a | ⟨a,_⟩ <;> rw [a] <;> decide

theorem Minor.distant (h : Minor x v) (out : ¬In x) (deep : Deep y) :
    ¬PieceAttacks b v x y := by
  unfold In at out
  unfold Deep at deep
  rcases h with e | ⟨e,far⟩ <;>
    simp only [PieceAttacks,e,PawnAttacks,fileDistance,Nat.dist] <;> omega

theorem Minor.misses (h : Minor m.src v) (out : ¬In m.src) (deep : Deep m.dst) :
    ¬PieceMovement p v m := by
  unfold In at out
  unfold Deep at deep
  rcases h with e | ⟨e,far⟩
  · intro act
    simp only [PieceMovement,e,IsPawnAdvance,IsPawnDoubleAdvance,IsPawnCapture,
      IsEnPassant,PawnAttacks,fileDistance,Nat.dist,Fin.ext_iff] at act
    rcases act with ⟨eq,_⟩|⟨eq,_⟩|⟨⟨a,_⟩,_⟩|⟨_,⟨a,_⟩,_⟩ <;> omega
  simp only [PieceMovement,e,fileDistance,Nat.dist]
  omega

theorem Same.clear (h : Same a b) (i : In x) (j : In y) :
    PathClear b x y ↔ PathClear a x y := by
  unfold PathClear
  exact forall_congr' fun _ ↦ forall_congr' fun step ↦ by rw [h _ (convex i j step)]

theorem Same.attack (h : Same a b) (i : In x) (j : In y) :
    PieceAttacks b v x y ↔ PieceAttacks a v x y := by
  cases kind : v.kind <;> simp only [PieceAttacks,kind,h.clear i j]

theorem Display.check (f : Display q p) (hit : InCheck q.board d) : InCheck p.board d := by
  have here (s : Square) (w) (eq : q.board s = some w) : In s := by
    by_contra out
    rw [f.clear _ out] at eq
    contradiction
  obtain ⟨k,hk,s,w,src,c,hit⟩ := hit
  have a := here k _ hk
  have b := here s _ src
  exact ⟨k,(f.same _ a).trans hk,s,w,(f.same _ b).trans src,c,(f.same.attack b a).mpr hit⟩

theorem Display.safe (f : Display q p) (inside : ∀ k, q.board k = some ⟨d,.king⟩ → Deep k)
    (ok : ¬InCheck q.board d) : ¬InCheck p.board d := by
  rintro ⟨k,hk,s,w,src,c,hit⟩
  have i : In k := by
    by_contra out
    exact (f.outside k out _ hk).notKing rfl
  have king := (f.same k i).symm.trans hk
  by_cases j : In s
  · exact ok ⟨k,king,s,w,(f.same _ j).symm.trans src,c,(f.same.attack j i).mp hit⟩
  exact (f.outside s j _ src).distant j (inside k king) hit

theorem Display.pseudo (f : Display q p) (i : In m.src) (j : In m.dst) :
    IsPseudoLegal p m ↔ IsPseudoLegal q m := by
  have mo (v : Piece) : PieceMovement p v m ↔ PieceMovement q v m := by
    have home := noHome i p.turn
    have notHome := noHome i q.turn
    cases kind : v.kind <;>
      simp [PieceMovement,kind,IsPawnAdvance,IsPawnCapture,IsPawnDoubleAdvance,
        IsEnPassant,IsCastling,home,notHome,f.same _ j,f.same.clear i j,f.quiet _ j,f.off]
  simp only [IsPseudoLegal,f.same _ i,f.turn,DestinationAllowed,f.same _ j,mo]

end Chess.Small.Wing
