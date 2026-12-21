module

public import ChessPerfectPlay.Chess5154.Moves

@[expose] public section

/-!
# Finite square sets for kernel evaluation

Squares use a1 = 0, b1 = 1, a2 = 8. The low 64 bits of a natural
number describe a set. The scanner visits only nonzero bits.
-/

namespace Chess.Bits

open Exec

def index (x : Square) : ℕ := x.file.val + 8*x.rank.val

def cell (n : ℕ) : Square := ⟨Fin.ofNat 8 n,Fin.ofNat 8 (n/8)⟩

theorem bound (x : Square) : index x < 64 := by unfold index; omega

@[simp] theorem cell_index (x : Square) : cell (index x) = x := by
  obtain ⟨a,b⟩ := x
  simp [index,cell,Fin.ofNat,Fin.ext_iff]
  all_goals omega

theorem index_cell {i : ℕ} (h : i < 64) : index (cell i) = i := by
  simp only [index,cell,Fin.ofNat]
  omega

theorem inj : Function.Injective index :=
  Function.LeftInverse.injective (fun x ↦ cell_index x : Function.LeftInverse cell index)

def has (a : ℕ) (x : Square) : Bool := a.testBit (index x)

@[simp] theorem has_and (a b : ℕ) (x : Square) :
    has (a &&& b) x = (has a x && has b x) := Nat.testBit_and ..

@[simp] theorem has_or (a b : ℕ) (x : Square) :
    has (a ||| b) x = (has a x || has b x) := Nat.testBit_or ..

def full : ℕ := 2^64-1

def except (a : ℕ) : ℕ := full ^^^ a

@[simp] theorem has_except (a : ℕ) (x : Square) : has (except a) x = !has a x := by
  rw [has,except,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [bound,has]

def put (a : ℕ) (x : Square) (b : Bool) : ℕ :=
  if b then a ||| 2^index x else a &&& except (2^index x)

@[simp] theorem has_put (a : ℕ) (x y : Square) (b : Bool) :
    has (put a x b) y = if y = x then b else has a y := by
  have f : has (2 ^ index x) y = decide (x = y) := by
    simp [has,Nat.testBit_two_pow, inj.eq_iff]
  cases b <;> simp only [put, Bool.false_eq_true, ite_false, ite_true, has_and, has_except,has_or,f] <;>
    split <;> grind

def collect (f : Square → Bool) : List Square → ℕ
  | [] => 0
  | x :: xs => if f x then 2^index x ||| collect f xs else collect f xs

theorem has_collect (f : Square → Bool) (xs : List Square) (s : Square) :
    has (collect f xs) s = true ↔ s ∈ xs ∧ f s = true := by
  induction xs with
  | nil => simp [collect,has]
  | cons a xs ih =>
    have e : has (2 ^ index a) s = decide (a = s) := by
      simp [has,Nat.testBit_two_pow,inj.eq_iff]
    rw [collect]
    split <;> simp only [has_or, Bool.or_eq_true, e, decide_eq_true_eq, ih,List.mem_cons] <;>
      grind

def mask (f : Square → Bool) : ℕ := collect f squares

@[simp] theorem has_mask (f : Square → Bool) (x : Square) : has (mask f) x = f x := by
  exact Bool.eq_iff_iff.mpr (by simp [mask,has_collect])

def scan : ℕ → ℕ → List Square
  | 0,_ => []
  | n+1,a => if a = 0 then [] else cell a.log2 :: scan n (a % 2^a.log2)

theorem scan_mem {n a : ℕ} (lt : a < 2^n) (le : n ≤ 64) (x : Square) :
    x ∈ scan n a ↔ has a x = true := by
  induction n generalizing a with
  | zero =>
    have e : a = 0 := by simpa using lt
    simp [e,scan,has]
  | succ n ih =>
    by_cases h : a = 0
    · simp [h,scan,has]
    have hl := (Nat.log2_lt h).mpr lt
    have hx : x = cell a.log2 ↔ a.log2 = index x := by
      rw [eq_comm (a := x)]
      constructor
      · exact fun e ↦ (index_cell (show a.log2 < 64 by omega)).symm.trans (congrArg index e)
      · exact fun e ↦ by rw [e,cell_index]
    have small : a % 2^a.log2 < 2^n := by
      exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [scan,h,ite_false,List.mem_cons,hx,ih small (by omega),has,
      Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (index x) a.log2 with l|e|g
    · simp [l,l.ne']
    · simp [e, Nat.testBit_log2 h]
    · simp [g.ne, Nat.testBit_lt_two_pow ((Nat.log2_lt h).mp g)]

def list (a : ℕ) := scan 64 (a % 2^64)

@[simp] theorem mem_list (a : ℕ) (x : Square) : x ∈ list a ↔ has a x = true := by
  rw [list,scan_mem (Nat.mod_lt _ (by positivity)) le_rfl]
  rw [has,Nat.testBit_mod_two_pow]
  simp [has,bound]

def nonempty (a : ℕ) := decide (a % 2^64 ≠ 0)

@[simp] theorem nonempty_iff (a : ℕ) : nonempty a = true ↔ ∃ x, has a x = true := by
  simp only [nonempty,decide_eq_true_eq]
  constructor
  · intro ne
    have small := (Nat.log2_lt ne).mpr (Nat.mod_lt a (show 0 < 2^64 by decide))
    refine ⟨cell (a%2^64).log2,?_⟩
    have bit := Nat.testBit_log2 ne
    rw [Nat.testBit_mod_two_pow] at bit
    rw [has,index_cell small]
    exact (Bool.and_eq_true .. ▸ bit).2
  rintro ⟨x,hx⟩ ne
  have bit : has (a%2^64) x = true := by
    rw [has,Nat.testBit_mod_two_pow]
    simpa [bound,has] using hx
  rw [ne] at bit
  simp [has] at bit

end Chess.Bits
