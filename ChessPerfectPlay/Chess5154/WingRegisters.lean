module

public import ChessPerfectPlay.Chess5154.BitState
public import ChessPerfectPlay.Chess5154.LongTrace

@[expose] public section

/-!
# Incremental repetition test for reversible knight sequences
-/

namespace Chess.Small.Wing.Run

open Bits

private theorem high (f : Square → Bool) {n : ℕ} (h : 64 ≤ n) (xs : List Square) :
    (collect f xs).testBit n = false := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have ne : index x ≠ n := ((bound x).trans_le h).ne
    unfold collect
    split
    · simp [Nat.testBit_or,ne,ih]
    exact ih

theorem bit_write (b : Board) (x : Square) (v : Option Piece) (f : Query) :
    build (fun y ↦ if y = x then v else b y) f = put (build b f) x (f v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 64
  · have t := update (known b) x v f (cell i)
    have u := known (fun y ↦ if y = x then v else b y) f (cell i)
    simpa only [has,index_cell h,write] using u.trans t.symm
  have lt := not_lt.mp h
  have ne := ((bound x).trans_le lt).ne
  unfold build mask put
  split <;> simp [Nat.testBit_or,Nat.testBit_and,high _ lt,ne]

/-- Track the two knight sets and the mover. If these do not match,
two histories cannot give the same repeated position. -/
structure Key where
  w : ℕ
  b : ℕ
  turn : Color
  deriving DecidableEq

def key (p : Position) : Key :=
  ⟨build p.board (on .white .knight),build p.board (on .black .knight),p.turn⟩

def keys (g : Game) := (g.previous.take g.current.halfmoveClock).map key

theorem more (p : Position) (xs : List Position) :
    (xs.map History.stamp).count (History.stamp p) ≤ (xs.map key).count (key p) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    have sub : History.stamp y = History.stamp p → key y = key p := by
      intro eq
      have same := History.stamp_eq.mp eq
      simp [key,same.board,same.2.1]
    by_cases t : History.stamp y = History.stamp p
    · simpa only [ite_eq_left t,ite_eq_left (sub t),add_le_add_iff_right] using Nat.add_le_add_right ih 1
    rw [ite_eq_right t,add_zero]
    exact ih.trans (Nat.le_add_right ..)

structure Cache where
  pair : Key
  busy : ℕ
  wp : ℕ
  bp : ℕ
  clock : ℕ
  old : List Key
  deriving DecidableEq

def state (g : Game) : Cache :=
  let b := g.current.board
  ⟨key g.current,build b occupied,build b (on .white .pawn),build b (on .black .pawn),
    g.current.halfmoveClock,keys g⟩

def Cache.live (s : Cache) : Bool := decide (s.clock < 150 ∧ s.old.count s.pair < 4)

theorem earlier {g : Game} (f : (state g).live) : History.below g := by
  obtain ⟨clk,ct⟩ := of_decide_eq_true f
  exact decide_eq_true ⟨clk,lt_of_le_of_lt (more _ _) ct⟩

end Chess.Small.Wing.Run
