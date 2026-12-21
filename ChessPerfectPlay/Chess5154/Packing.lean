module

public import ChessPerfectPlay.Chess5154.Crosstable

@[expose] public section

/-!
# Counting Black wins using disjoint chains of opening cells

For files i,j the cells (S i,S j), (S j,D i), (D i,D j) form a
three-vertex path. At most two can be Black wins, and a win in the
middle excludes both ends. (S i,K h) and (K h,D i) form a pair.
All other cells are unconstrained by these inequalities.
-/

namespace Chess.Tempo.Grid

abbrev Entries := Move → Move → ℕ

def total (f : Entries) := ∑ a, ∑ b, f a b

def middle (f : Entries) := ∑ i : File, ∑ j : File, f (S j) (D i)

def chain (f : Entries) (i j : File) :=
  f (S i) (S j) + f (S j) (D i) + f (D i) (D j)

def duo (f : Entries) (i : File) (h : Jump) := f (S i) (K h) + f (K h) (D i)

def rest (f : Entries) (a : Move) :=
  (∑ j, f a (S j)) + ∑ h, f a (K h)

theorem grouping (g : Move → ℕ) :
    ∑ a, g a = (∑ i, g (S i)) + (∑ i, g (D i)) + ∑ j, g (K j) := by
  unfold S D K
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]

theorem partition (f : Entries) :
    total f = (∑ i, ∑ j, chain f i j) + (∑ i, ∑ h, duo f i h) +
      (∑ i, rest f (D i)) + (∑ h, rest f (K h)) := by
  unfold total
  rw [grouping]
  simp_rw [grouping (f _)]
  simp only [chain,duo,rest,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ f (S j) (D i)),
    Finset.sum_comm (f := fun i j ↦ f (K j) (D i))]
  omega

structure Compatible (f : Entries) : Prop where
  one : ∀ a b, f a b ≤ 1
  edge : ∀ i a, f (S i) a + f a (D i) ≤ 1

theorem compatible : Compatible (mark .black) := ⟨cap _,adjacent⟩

variable {f : Entries}

theorem Compatible.triple (h : Compatible f) (i j : File) :
    chain f i j + f (S j) (D i) ≤ 2 := by
  have := h.edge i (S j)
  have := h.edge j (D i)
  unfold chain
  omega

theorem Compatible.rest (h : Compatible f) (a : Move) : Grid.rest f a ≤ 12 := by
  have fp := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h.one a (S i))
  have kp := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h.one a (K j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at fp kp
  unfold Grid.rest
  omega

theorem Compatible.weighted (h : Compatible f) : total f + middle f ≤ 304 := by
  have triples := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h.triple i j
  have doubles := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ show duo f i j ≤ 1 from h.edge i (K j)
  have otherD := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h.rest (D i)
  have otherK := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h.rest (K i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Finset.sum_add_distrib] at triples doubles otherD otherK
  rw [partition,middle]
  omega

theorem weighted : total (mark .black) + middle (mark .black) ≤ 304 := compatible.weighted

theorem upper : total (mark .black) ≤ 304 := le_trans (Nat.le_add_right ..) weighted

end Chess.Tempo.Grid
