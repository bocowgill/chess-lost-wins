module

public import ChessPerfectPlay.Chess5154.WingPlay

@[expose] public section

/-!
# A checkable condition for reusing a whole file-local mating attack
-/

namespace Chess.Small.Wing

open Exec Script.Blind

def narrowBoard (b : Board) : Board := fun x ↦ if Deep x then b x else none

def test (q : Position) :=
  inCheck (narrowBoard q.board) q.turn &&
    (squares.all fun s ↦ decide (q.board s = some ⟨q.turn,.pawn⟩ →
      (q.turn = .white → s.rank ≠ 1) ∧ (q.turn = .black → s.rank ≠ 6)))

variable {q p : Position} {v : Piece} {b : Board} {x k : Square} {m : Ply}

theorem narrow_piece (h : narrowBoard b x = some v) : Deep x ∧ b x = some v := by
  unfold narrowBoard at h
  split at h <;> simp_all

theorem projectile (a : Deep x) (bnd : Deep k) (h : PieceAttacks (narrowBoard b) v x k) :
    PieceAttacks b v x k := by
  have cl : PathClear (narrowBoard b) x k → PathClear b x k := by
    intro free s between
    simpa only [narrowBoard,ite_eq_left (a.between bnd between)] using free s between
  cases z : v.kind <;> simp only [PieceAttacks,z] at h ⊢ <;> tauto

theorem tested (h : test q) : ∃ x k, Attack q x k := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,mem_squares,true_implies,
    decide_eq_true_eq,inCheck_iff] at h
  obtain ⟨⟨k,hk,x,v,src,c,atk⟩,more⟩ := h
  obtain ⟨i,hx⟩ := narrow_piece src
  obtain ⟨j,king⟩ := narrow_piece hk
  exact ⟨x,k,king,⟨v,hx,c,projectile i j atk⟩,i,j,more⟩

/-- Verify a list of literal attacking moves on the stripped board only. -/
def inspect : List Ply → Position → Bool
  | [],_ => false
  | a :: xs,q =>
    let next := play q a
    decide (In a.src ∧ In a.dst) && Exec.legal q a &&
    decide (next.enPassantTarget = none) &&
    (squares.all fun z ↦ decide (next.board z = some ⟨q.turn,.king⟩ → Deep z)) &&
    test next && (Exec.moves next).all fun m ↦ inspect xs (play next m)

theorem applies (xs : List Ply) {z : Ply} (f : Display q p) (ok : inspect xs q) :
    Script.run eight (put xs .stop) p z = true := by
  induction xs generalizing q p z with
  | nil => contradiction
  | cons a xs ih =>
    simp only [inspect,Bool.and_eq_true,List.all_eq_true,mem_squares,true_implies,
      Exec.legal_iff,Exec.mem_moves,decide_eq_true_eq,play_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨i,j⟩,act⟩,ep⟩,stay⟩,alarm⟩,more⟩ := ok
    obtain ⟨x,k,hit⟩ := tested alarm
    obtain ⟨move,nxt,off⟩ := f.play i j act ep stay
    have danger : InCheck (applyPly p a).board (applyPly p a).turn := by
      rw [nxt.turn]
      exact nxt.check hit.active
    simp only [put,Script.run,Script.against,Bool.and_eq_true,play_eq,
      eight.correct,List.all_eq_true,eight.complete,Bool.or_eq_true,inCheck_iff]
    refine ⟨move,.inl danger,?_⟩
    intro r leg
    obtain ⟨inside,next⟩ := hit.counter nxt off leg
    exact ih next (more _ inside)

theorem size (xs : List Ply) : (put xs .stop).height = xs.length := by
  induction xs <;> simp_all [put,Script.height]

end Chess.Small.Wing
