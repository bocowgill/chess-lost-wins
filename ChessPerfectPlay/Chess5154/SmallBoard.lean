module

public import ChessPerfectPlay.Chess5154.Sanctuary
public import ChessPerfectPlay.Chess5154.Moves

@[expose] public section

/-!
# Rectangular games inside the eight-square coordinate system

A smaller board uses single pawn steps and ordinary captures,
promotion at its own edge, no en passant and no castling. The
bishop promotion switch allows the Los Alamos convention. Board
effects use the frozen function. No play ever wraps around an edge.
The orthodox instance uses the *original* legal move predicate.
-/

namespace Chess.Small

structure Rect where
  left : ℕ
  right : ℕ
  bottom : ℕ
  top : ℕ

def Rect.on (r : Rect) (s : Square) :=
  r.left ≤ s.file.val ∧ s.file.val ≤ r.right ∧
  r.bottom ≤ s.rank.val ∧ s.rank.val ≤ r.top

instance (r : Rect) (s : Square) : Decidable (r.on s) := by unfold Rect.on; infer_instance

theorem Rect.segment {r : Rect} {x y z : Square} (a : r.on x) (b : r.on y)
    (step : OnOpenSegment x y z) : r.on z := by
  unfold Rect.on at *
  simp only [OnOpenSegment,StrictlyBetween,min_lt_iff,lt_max_iff] at step
  rcases step with ⟨_,eq,_⟩|⟨_,eq,_⟩|⟨_,_,_,_⟩
  · rw [eq]; omega
  · rw [eq]; omega
  · omega

def Rect.last (r : Rect) (c : Color) := if c = .white then r.top else r.bottom

def Promotes (r : Rect) (v : Piece) (m : Ply) :=
  v.kind = .pawn ∧ m.dst.rank.val = r.last v.color

def Promotion (r : Rect) (bishops : Bool) (v : Piece) (m : Ply) :=
  if v.kind = .pawn ∧ m.dst.rank.val = r.last v.color then
    ∃ k, m.promotion = some k ∧ k ≠ .king ∧ k ≠ .pawn ∧ (k = .bishop → bishops = true)
  else m.promotion = none

def Motion (p : Position) (v : Piece) (m : Ply) :=
  if v.kind = .pawn then
    IsPawnAdvance p.board v.color m.src m.dst ∨ IsPawnCapture p.board v m.src m.dst
  else PieceAttacks p.board v m.src m.dst

def Legal (r : Rect) (bishops : Bool) (p : Position) (m : Ply) :=
  r.on m.src ∧ r.on m.dst ∧
  (∃ v, p.board m.src = some v ∧ v.color = p.turn ∧ m.src ≠ m.dst ∧
    DestinationAllowed p m ∧ Promotion r bishops v m ∧ Motion p v m) ∧
  ¬InCheck (applyBoard p m) p.turn

structure Rules where
  rect : Rect
  legal : Position → Ply → Prop
  effect : ∀ {p m}, legal p m → rect.on m.src ∧ rect.on m.dst ∧
    (∃ v, p.board m.src = some v ∧ v.color = p.turn ∧ m.src ≠ m.dst ∧
      DestinationAllowed p m ∧ (v.kind ≠ .pawn → m.promotion = none) ∧ PieceMovement p v m) ∧
    ¬InCheck (applyBoard p m) p.turn
  ordinary : ∀ {p m v}, rect.on m.src → rect.on m.dst →
    p.board m.src = some v → v.color = p.turn → m.src ≠ m.dst →
    p.board m.dst = none → v.kind ≠ .pawn → m.promotion = none →
    PieceAttacks p.board v m.src m.dst → ¬InCheck (applyBoard p m) p.turn →
    legal p m

private theorem movement {p : Position} {m : Ply} {v : Piece} (act : Motion p v m) :
    PieceMovement p v m := by
  cases h : v.kind <;> simp only [Motion,PieceAttacks,PieceMovement,h,reduceCtorEq,
    ite_true,ite_false] at act ⊢
  · exact .inl act.2
  · exact act.2
  · exact act.2
  · exact act.2
  · exact act
  exact act.imp_right fun take ↦ .inr (.inl take)

def mini (r : Rect) (bishops : Bool) : Rules where
  rect := r
  legal := Legal r bishops
  effect := by
    rintro p m ⟨x,y,⟨v,src,col,ne,dst,pr,mo⟩,king⟩
    refine ⟨x,y,⟨v,src,col,ne,dst,fun h ↦ ?_,movement mo⟩,king⟩
    simpa [Promotion,h] using pr
  ordinary := by
    intro p m v x y src col ne empty nonpawn no hit safe
    exact ⟨x,y,⟨v,src,col,ne,by simp [DestinationAllowed,empty],by simp [Promotion,nonpawn,no],
      by simpa [Motion,nonpawn] using hit⟩,safe⟩

/-- Authors' b2–f6 coordinates. -/
def gardner := mini ⟨1,5,1,5⟩ true

def orthodox : Rules where
  rect := ⟨0,7,0,7⟩
  legal := IsLegalPly
  effect := by
    rintro p m ⟨⟨v,src,col,ne,dst,pr,mo⟩,king⟩
    exact ⟨by simp [Rect.on]; omega,by simp [Rect.on]; omega,
      ⟨v,src,col,ne,dst,Progress.no_promotion pr,mo⟩,king⟩
  ordinary := by
    intro p m v _ _ src col ne empty nonpawn no hit safe
    exact ⟨⟨v,src,col,ne,by simp [DestinationAllowed,empty],by simp [ValidPromotion,nonpawn,no],
      movement (by simpa [Motion,nonpawn] using hit)⟩,safe⟩

end Chess.Small
