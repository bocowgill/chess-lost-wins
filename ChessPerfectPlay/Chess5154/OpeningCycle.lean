module

public import ChessPerfectPlay.Chess5154.Switches
public import ChessPerfectPlay.Chess5154.Window
public import ChessPerfectPlay.Chess5154.Packing

@[expose] public section

/-!
# What an initial Black win would force among the twenty openings

The vertices are actual move types. An arrow is a full-length Black
win after the indexed first move and the reflected response. A winning
response in every row forces a directed cycle. If no pair loses for
the first player in both orders, that cycle has length at least three.
-/

namespace Chess.Tempo.Grid

open Opening Mirror

def Mutual (c : Color) := ∃ a b, Value c a b ∧ Value c b a

def Circuit (R : Move → Move → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∃ x : ℕ → Move, x n = x 0 ∧ Set.InjOn x (Set.Iio n) ∧
    ∀ i < n, R (x i) (x (i+1))

def Strict (a b : Move) := Value .black a b ∧ ¬Value .black b a

theorem vertices : Fintype.card Move = 20 := by simp [Move,File,Jump]

theorem black_wins : Wins .black ↔ ∀ a, ∃ b, Value .black a b := by
  rw [Threat.wins_iff,black_attack]
  constructor
  · intro h a
    obtain ⟨m,hm,win⟩ := h _ (row a)
    obtain ⟨b,rfl⟩ := col_onto hm
    exact ⟨_,win⟩
  intro h m hm
  obtain ⟨a,rfl⟩ := row_onto hm
  obtain ⟨b,win⟩ := h a
  exact ⟨_,col b,win⟩

theorem white_wins : Wins .white ↔ ∃ a, ∀ b, Value .white a b := by
  rw [Threat.wins_iff,white_attack]
  constructor
  · rintro ⟨m,hm,win⟩
    obtain ⟨a,rfl⟩ := row_onto hm
    exact ⟨a,fun b ↦ win _ (col b)⟩
  rintro ⟨a,win⟩
  refine ⟨_,row a,fun m hm ↦ ?_⟩
  obtain ⟨b,rfl⟩ := col_onto hm
  exact win b

theorem size_bound {n : ℕ} {R : Move → Move → Prop} (h : Circuit R n) : n ≤ 20 := by
  obtain ⟨_,x,_,inj,_⟩ := h
  have f : Function.Injective (fun i : Fin n ↦ x i.val) := fun i j e ↦
    Fin.ext (inj (show i.val < n from i.isLt) (show j.val < n from j.isLt) e)
  simpa [vertices] using Fintype.card_le_of_injective _ f

theorem forced_circuit (win : Wins .black) :
    ∃ n, n ≤ 20 ∧ Circuit (Value .black) n := by
  choose f hf using black_wins.mp win
  obtain ⟨n,hn,x,stop,inj,step⟩ := Tandem.periodic (S 0) f
  have h : Circuit (Value .black) n :=
    ⟨hn,x,stop,inj,fun i _ ↦ (step i).symm ▸ hf _⟩
  exact ⟨_,size_bound h,h⟩

theorem either (win : Wins .black) :
    Mutual .black ∨ ∃ n, 3 ≤ n ∧ n ≤ 20 ∧ Circuit Strict n := by
  by_cases m : Mutual .black
  · exact .inl m
  obtain ⟨n,le,hn,x,close,inj,hold⟩ := forced_circuit win
  have strict (i) (hi : i < n) : Strict (x i) (x (i+1)) :=
    ⟨hold i hi,fun rev ↦ m ⟨_,_,hold i hi,rev⟩⟩
  have lt : 3 ≤ n := by
    by_contra! small
    interval_cases n
    · have e := hold 0 (by decide)
      exact m ⟨_,_,e,by simpa [close] using e⟩
    · have e := hold 1 (by decide)
      exact m ⟨_,_,hold 0 (by decide),by simpa [close] using e⟩
  exact .inr ⟨_,lt,le,hn,x,close,inj,strict⟩

theorem white_mutual (win : Wins .white) : ∃ a, Value .white a a := by
  obtain ⟨a,h⟩ := white_wins.mp win
  exact ⟨_,h a⟩

noncomputable def dual (c : Color) (a b : Move) := mark c a b * mark c b a
noncomputable def loops (c : Color) := ∑ a : Move, mark c a a

theorem paired (c : Color) :
    2 * total (mark c) ≤ 380 + total (dual c) + loops c := by
  have localBound (a b : Move) :
      mark c a b + mark c b a + (if a = b then 1 else 0) ≤
      1 + dual c a b + (if a = b then mark c a a else 0) := by
    by_cases e : a = b
    · subst b
      have ha := cap c a a
      simp only [dual]
      generalize mark c a a = x at *
      interval_cases x <;> decide
    simp only [dual,ite_eq_right e]
    have ha := cap c a b
    have hb := cap c b a
    generalize mark c a b = x at *
    generalize mark c b a = y at *
    interval_cases x <;> interval_cases y <;> decide
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ localBound a b
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,vertices,smul_eq_mul] at h
  unfold total loops
  rw [Finset.sum_comm (f := fun a b ↦ mark c b a)] at h
  omega

theorem no_reciprocal (c : Color) (h : ¬Mutual c) : total (mark c) ≤ 190 := by
  have no (a : Move) : mark c a a = 0 :=
    mark_no fun H ↦ h ⟨_,_,H,H⟩
  have gone (a b : Move) : dual c a b = 0 := by
    by_cases yes : Value c a b
    · simp [dual,mark_no (show ¬Value c b a from fun H ↦ h ⟨a,b,yes,H⟩)]
    simp [dual,mark_no yes]
  have le := paired c
  simp only [loops,no,total,gone,Finset.sum_const_zero] at le
  unfold total
  omega

end Chess.Tempo.Grid
