module

public import ChessPerfectPlay.Chess5154.Uniform

@[expose] public section

/-!
# Reindex the full two-ply opening table by kind of move

Both axes are indexed from White's perspective. The column move
is color-reflected back to Black. The two maps are bijective on the
actual lists. No position values are computed by this indexing.
-/

namespace Chess.Tempo.Grid

open Opening Mirror

abbrev File := Fin 8
abbrev Jump := Fin 4
abbrev Move := (File ⊕ File) ⊕ Jump

def S (i : File) : Move := .inl (.inl i)
def D (i : File) : Move := .inl (.inr i)
def K (i : Jump) : Move := .inr i

def act : Move → Ply
  | .inl (.inl i) => one i
  | .inl (.inr i) => mv (push i)
  | .inr i =>
    let f : BoardIndex := if i.val < 2 then 1 else 6
    let g : BoardIndex := ![0,2,5,7] i
    ⟨⟨f,0⟩,⟨g,2⟩,none⟩

def reply (b : Move) : Ply := mv (act b)

theorem size : Fintype.card (Move × Move) = 400 := by simp [Move,File,Jump]

theorem row (a : Move) : act a ∈ white := by
  rcases a with (i|i)|i
  · exact one_mem i
  · exact back (push_mem i)
  fin_cases i <;> decide

theorem col (a : Move) : reply a ∈ black := reflect (row a)

theorem unique : Function.Injective act := by
  have h : ∀ a b : Move, act a = act b → a = b := by decide +kernel
  exact fun a b ↦ h a b

theorem unique_col : Function.Injective reply := by
  intro a b e
  exact unique (by simpa only [reply,mv_mv] using congrArg mv e)

theorem row_onto {m : Ply} (h : m ∈ white) : ∃ a, act a = m := by
  unfold white at h
  fin_cases h <;> decide +kernel

theorem col_onto {m : Ply} (h : m ∈ black) : ∃ b, reply b = m := by
  obtain ⟨a,e⟩ := row_onto (back h)
  exact ⟨a,by rw [reply,e,mv_mv]⟩

def Value (c : Color) (a b : Move) := Threat c (pair (act a) (reply b))

open scoped Classical in
noncomputable def mark (c : Color) (a b : Move) : ℕ := if Value c a b then 1 else 0

theorem mark_yes {c : Color} {a b : Move} (h : Value c a b) : mark c a b = 1 :=
  ite_eq_left h

theorem mark_no {c : Color} {a b : Move} (h : ¬Value c a b) : mark c a b = 0 :=
  ite_eq_right h

theorem transposed {i : File} {a : Move} (h : Value .black (S i) a) :
    Value .white a (D i) := by
  have hr := reverse_win i (row a) h
  unfold Value
  simpa only [D,reply,act,mv_mv,direct] using hr

theorem white_safe_iff : WhiteCanAvoidLoss ↔ ∃ a, ∀ b, ¬Value .black a b := by
  rw [white_defense]
  constructor
  · rintro ⟨m,hm,safe⟩
    obtain ⟨a,rfl⟩ := row_onto hm
    exact ⟨a,fun b ↦ safe _ (col b)⟩
  rintro ⟨a,safe⟩
  refine ⟨_,row a,?_⟩
  intro m hm
  obtain ⟨b,rfl⟩ := col_onto hm
  exact safe b

theorem black_safe_iff : BlackCanAvoidLoss ↔ ∀ a, ∃ b, ¬Value .white a b := by
  rw [black_defense]
  constructor
  · intro h a
    obtain ⟨m,hm,safe⟩ := h _ (row a)
    obtain ⟨b,rfl⟩ := col_onto hm
    exact ⟨b,safe⟩
  intro h m hm
  obtain ⟨a,rfl⟩ := row_onto hm
  obtain ⟨b,hb⟩ := h a
  exact ⟨_,col b,hb⟩

theorem cap (c : Color) (a b : Move) : mark c a b ≤ 1 := by
  unfold mark
  split <;> decide

theorem adjacent (i : File) (a : Move) : mark .black (S i) a + mark .black a (D i) ≤ 1 := by
  by_cases h : Value .black (S i) a
  · have w : Threat .white (pair (act a) (reply (D i))) := transposed h
    rw [mark_yes h,mark_no (show ¬Value .black a (D i) from w.exclusive)]
  rw [mark_no h,zero_add]
  exact cap _ _ _

end Chess.Tempo.Grid
