module

public import ChessPerfectPlay.Chess5154.CheckPatrol

@[expose] public section

/-!
# Accounting for captures

A legal ply preserves the number of men of the moving color. The opponent
loses exactly one man on a capture. The count includes kings. Promotions
replace a pawn, castling moves two men and en passant removes a man off
the destination square.
-/

namespace Chess.Roster

open Finset Cover

def unit (d : Color) (pc : Option Piece) : ℕ :=
  Option.casesOn pc 0 (fun v ↦ if v.color = d then 1 else 0)

def count (d : Color) (b : Board) := ∑ s, unit d (b s)

variable {c d : Color} {b : Board} {p : Position} {x y : Square} {m : Ply} {v : Piece}

theorem initial (c : Color) : count c initialBoard = 16 := by
  cases c <;> decide +kernel

def set (b : Board) (s : Square) (a : Option Piece) : Board :=
  fun t ↦ if t = s then a else b t

theorem count_set (c : Color) (b : Board) (s : Square) (a : Option Piece) :
    count c (set b s a) + unit c (b s) = count c b + unit c a := by
  have eq : ∑ t ∈ univ.erase s, unit c (set b s a t) =
      ∑ t ∈ univ.erase s, unit c (b t) := by
    apply sum_congr rfl
    intro t ht
    rw [set,ite_eq_right (mem_erase.mp ht).1]
  unfold count
  rw [← add_sum_erase _ _ (mem_univ s),← add_sum_erase _ (fun t ↦ unit c (b t))
      (mem_univ s),eq, set, ite_eq_left rfl]
  omega

theorem moved (c : Color) (v : Piece) (m : Ply) :
    unit c (some (movedPiece v m)) = unit c (some v) := by
  simp [unit,moved_color]

private theorem normal (c : Color)
    (hs : p.board m.src = some v) (ne : m.src ≠ m.dst)
    (hc : castleSide? v m = none) (no : ¬IsEnPassant p v m) :
    count c (applyBoard p m) + unit c (p.board m.dst) = count c p.board := by
  have eq : applyBoard p m =
      set (set p.board m.src none) m.dst (some (movedPiece v m)) := by
    funext s
    simp [applyBoard,hs,hc,no,set]
  rw [eq]
  have h₁ := count_set c p.board m.src none
  have h₂ := count_set c (set p.board m.src none) m.dst (some (movedPiece v m))
  rw [moved,show set p.board m.src none m.dst = p.board m.dst from ite_eq_right ne.symm] at h₂
  rw [hs,show unit c none = 0 from rfl] at h₁
  omega

private theorem passing (c : Color)
    (hs : p.board m.src = some v) (ne : m.src ≠ m.dst)
    (hc : castleSide? v m = none) (ep : IsEnPassant p v m) :
    count c (applyBoard p m) + unit c (some ⟨v.color.other,.pawn⟩) = count c p.board := by
  have e₁ : m.src ≠ enPassantCapturedSquare m := by
    intro bad
    have eq := congrArg Square.file bad
    have f := ep.2.1.1
    change m.src.file = m.dst.file at eq
    simp [fileDistance,eq] at f
  have e₂ : m.dst ≠ enPassantCapturedSquare m := by
    intro bad
    have := ep.2.2.2.2
    rw [←bad,ep.2.2.2.1] at this
    contradiction
  let b₁ := set p.board (enPassantCapturedSquare m) none
  let b₂ := set b₁ m.src none
  have eq : applyBoard p m = set b₂ m.dst (some (movedPiece v m)) := by
    funext s
    simp [applyBoard,hs,hc,ep,b₁,b₂,set]
  rw [eq]
  have h₁ := count_set c p.board (enPassantCapturedSquare m) none
  have h₂ := count_set c b₁ m.src none
  have h₃ := count_set c b₂ m.dst (some (movedPiece v m))
  rw [ep.2.2.2.2,show unit c none = 0 from rfl] at h₁
  rw [show b₁ m.src = some v by simp [b₁,set,e₁,hs],show unit c none = 0 from rfl] at h₂
  rw [moved,show b₂ m.dst = none by simp [b₂,b₁,set,ne.symm,e₂,ep.2.2.2.1]] at h₃
  change _ + 0 = _ at h₃
  change count c b₂ + _ = _ at h₂
  change count c b₁ + _ = _ at h₁
  omega

private theorem castle (c : Color) {side : CastleSide}
    (hs : p.board m.src = some v) (ne : m.src ≠ m.dst)
    (hc : castleSide? v m = some side) (move : PieceMovement p v m) :
    count c (applyBoard p m) = count c p.board := by
  obtain ⟨_,src,dst,r,mt⟩ := Progress.castle_info hc move
  let x := rookHome v.color side
  let y := castleRookDestination v.color side
  have dif : y ≠ x ∧ m.src ≠ x ∧ m.src ≠ y ∧ m.dst ≠ x ∧ m.dst ≠ y := by
    rw [src,dst]
    unfold x y
    cases v.color <;> cases side <;> decide
  have empty : p.board y = none := by
    have h := move
    have king := (Progress.castle_info hc move).1
    simp only [PieceMovement,king] at h
    rcases h with h | ⟨s,e,_,t,_,_,clear,_⟩
    · rw [src,dst] at h
      have bad : ∀ a s, ¬ fileDistance (kingHome a) (castleKingDestination a s) ≤ 1 := by
        intro a s
        cases a <;> cases s <;> decide
      exact (bad _ _ h.1).elim
    have col : v.color = p.turn := congrArg Piece.color e
    have ident : side = s := by
      rw [←col,dst] at t
      have inj : ∀ a, Function.Injective (castleKingDestination a) := by
        intro a i j
        cases a <;> cases i <;> cases j <;> decide
      exact inj _ t
    subst s
    apply clear
    rw [src,←col]
    unfold y
    cases v.color <;> cases side <;> decide
  obtain ⟨yx,sx,sy,dx,dy⟩ := dif
  let rook := some (Piece.mk v.color .rook)
  let b₁ := set p.board x none
  let b₂ := set b₁ y rook
  let b₃ := set b₂ m.src none
  have eq : applyBoard p m = set b₃ m.dst (some (movedPiece v m)) := by
    funext s
    simp [applyBoard,hs,hc,b₃,b₂,b₁,x,y,rook,set]
  rw [eq]
  have h₁ := count_set c p.board x none
  have h₂ := count_set c b₁ y rook
  have h₃ := count_set c b₂ m.src none
  have h₄ := count_set c b₃ m.dst (some (movedPiece v m))
  change count c b₁ + unit c (p.board x) = _ + 0 at h₁
  rw [show p.board x = rook from r] at h₁
  rw [show b₁ y = none by simp [b₁,set,yx,empty]] at h₂
  change count c b₂ + 0 = _ at h₂
  rw [show b₂ m.src = some v by simp [b₂,b₁,set,sx,sy,hs]] at h₃
  change count c b₃ + _ = _ + 0 at h₃
  rw [moved,show b₃ m.dst = none by simp [b₃,b₂,b₁,set,ne.symm,dx,dy,mt]] at h₄
  change _ + 0 = _ at h₄
  omega


open Classical in
/-- Exact accounting for both colors, with no assumption of reachability. -/
theorem step (c : Color) (h : IsLegalPly p m) :
    count c (applyPly p m).board + (if c = p.turn.other ∧ IsCapture p m then 1 else 0)
    = count c p.board := by
  obtain ⟨⟨pc,hs,col,ne,hd,_,move⟩,_⟩ := h
  change count c (applyBoard p m) + _ = _
  cases k : castleSide? pc m with
  | some side =>
    obtain ⟨king,_,_,_,empty⟩ := Progress.castle_info k move
    have no : ¬IsCapture p m := by simp [IsCapture,empty,hs,IsEnPassant,king]
    rw [castle c hs ne k move]
    simp [no]
  | none =>
    by_cases ep : IsEnPassant p pc m
    · have yes : IsCapture p m := .inr ⟨_,hs,ep⟩
      have eq := passing c hs ne k ep
      rw [←eq]
      simp [unit,col,yes,eq_comm]
    have eq := normal c hs ne k ep
    rw [←eq]
    have iff : IsCapture p m ↔ p.board m.dst ≠ none := by simp [IsCapture,hs,ep]
    unfold DestinationAllowed at hd
    cases ht : p.board m.dst with
    | none => simp [iff,ht,unit]
    | some w =>
      rw [ht] at hd
      simp [unit,hd.1,iff,ht,eq_comm]

theorem nonincreasing (c : Color) (h : IsLegalPly p m) :
    count c (applyPly p m).board ≤ count c p.board := by
  exact (Nat.le_add_right ..).trans (step c h).le

theorem bound {g : Game} (c : Color) (hg : Reachable g) : count c g.current.board ≤ 16 := by
  induction hg with
  | initial => exact (initial c).le
  | play _ leg ih => exact (nonincreasing _ leg.2).trans ih

theorem moving (h : IsLegalPly p m) :
    count p.turn (applyPly p m).board = count p.turn p.board := by
  simpa [Ne.symm (apart p.turn)] using step p.turn h

theorem captured (h : IsLegalPly p m) (cap : IsCapture p m) :
    count p.turn.other (applyPly p m).board + 1 = count p.turn.other p.board := by
  simpa [cap] using step p.turn.other h

theorem untouched (c : Color) (h : IsLegalPly p m) (free : ¬IsCapture p m) :
    count c (applyPly p m).board = count c p.board := by
  simpa [free] using step c h

theorem detect {t : Mask} (fit : Fits t b) (all : count c (fun s ↦ (t s).join) = count c b)
    (on : b x = some v) (cv : v.color = c) : t x = some (some v) := by
  let k := fun s ↦ unit c (t s).join
  let w := fun s ↦ unit c (b s)
  have le (s) : k s ≤ w s := by
    unfold k w
    cases h : t s with
    | none => exact Nat.zero_le _
    | some a => rw [fit s a h]; exact le_rfl
  have eq : k x = w x := by
    have aux : ∑ s ∈ univ.erase x, k s ≤ ∑ s ∈ univ.erase x, w s :=
      sum_le_sum fun s _ ↦ le s
    change ∑ s, k s = ∑ s, w s at all
    rw [← add_sum_erase _ k (mem_univ x),← add_sum_erase _ w (mem_univ x)] at all
    have := le x
    omega
  cases h : t x with
  | some a => exact congrArg some ((fit _ _ h).symm.trans on)
  | none => simp [k,w,h,unit,cv,on] at eq

end Chess.Roster
