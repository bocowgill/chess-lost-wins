module

public import ChessPerfectPlay.Chess5154.Orbit

@[expose] public section

/-!
# An alternating cycle of strict responses

If all first moves have independent winning replies, but none can
answer each other, a finite cycle with at least two distinct moves
on each board is unavoidable. Reversing either order in the cycle
changes the answer to "can the second player win?".
-/

namespace Chess.Tandem

open Function

theorem periodic {α : Type} [Finite α] (x : α) (f : α → α) :
    ∃ n : ℕ, 0 < n ∧ ∃ X : ℕ → α, X n = X 0 ∧ Set.InjOn X (Set.Iio n) ∧
      ∀ i, X (i+1) = f (X i) := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ f^[i] x)
  have cycle : ∃ y, 0 < minimalPeriod f y := by
    wlog h : i < j generalizing i j
    · exact this _ _ ne.symm eq.symm (by omega)
    have hp : IsPeriodicPt f (j-i) (f^[i] x) := by
      change f^[j-i] (f^[i] x) = f^[i] x
      rw [←iterate_add_apply,Nat.sub_add_cancel h.le]
      exact eq.symm
    exact ⟨_,hp.minimalPeriod_pos (by omega)⟩
  obtain ⟨y,hy⟩ := cycle
  exact ⟨_,hy,fun i ↦ f^[i] y,isPeriodicPt_minimalPeriod f y,
    iterate_injOn_Iio_minimalPeriod,fun i ↦ iterate_succ_apply' _ _ _⟩

def Switching (g h : Game) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ x y : ℕ → Ply,
    x n = x 0 ∧ Set.InjOn x (Set.Iio n) ∧ Set.InjOn y (Set.Iio n) ∧
    ∀ i < n, Strict g h (x i) (y i) ∧ Strict h g (y i) (x (i+1))

abbrev Choices (g : Game) := {m : Ply // IsLegalPly g.current m}

theorem finite_choices (g : Game) : Finite (Choices g) := by
  let f : Choices g → {m | m ∈ Exec.moves g.current} :=
    fun m ↦ ⟨m.val,(Exec.mem_moves ..).mpr m.property⟩
  let _ := (Exec.moves g.current).finite_toSet.fintype
  exact Finite.of_injective f fun _ _ h ↦ Subtype.ext (congrArg (fun m : {m | m ∈ Exec.moves g.current} ↦ m.val) h)

variable {g h : Game} {a b : Ply}

theorem Strict.not_reverse (edge : Strict g h a b) : ¬Strict h g b a :=
  fun rev ↦ History.exclusive edge.2.1 rev.2.2

private theorem across (p : Pair .black g h) (stop : Blocked .black g h)
    (good : ¬Conflict g h) :
    ∃ f : Choices g → Choices h, ∀ a, Strict g h a.val (f a).val := by
  have all (m : Choices g) : ∃ b : Choices h, Strict g h m.val b.val := by
    obtain ⟨b,edge⟩ := alternative p stop good m.property
    exact ⟨⟨b,edge.1.2.1.1⟩,edge⟩
  exact Classical.axiomOfChoice all

theorem cycle (p : Pair .black g h) (stop : Blocked .black g h)
    (left : ¬Conflict g h) (right : ¬Conflict h g) : Switching g h := by
  let _ := finite_choices g
  obtain ⟨f,hf⟩ := across p stop left
  obtain ⟨q,hq⟩ := across p.flip stop.flip right
  obtain ⟨a,ha⟩ := p.live.hasMove
  obtain ⟨n,hn,x,last,inj,step⟩ := periodic (α := Choices g) ⟨a,ha⟩ (q ∘ f)
  have edges (i) : Strict g h (x i).val (f (x i)).val ∧
      Strict h g (f (x i)).val (x (i+1)).val := by
    rw [step]; exact ⟨hf (x i),hq (f (x i))⟩
  have large : 2 ≤ n := by
    by_contra! small
    have e : x 1 = x 0 := by rw [show 1 = n by omega,last]
    obtain ⟨e₁,e₂⟩ := edges 0
    exact e₁.not_reverse (by simpa [e] using e₂)
  refine ⟨n,large,fun i ↦ (x i).val,fun i ↦ (f (x i)).val,congrArg Subtype.val last,
    fun i hi j hj he ↦ inj hi hj (Subtype.ext he),?_,fun i _ ↦ edges i⟩
  intro i hi j hj e
  change i < n at hi
  change j < n at hj
  have u : x (i+1) = x (j+1) := by
    rw [step,step,comp_apply,comp_apply,Subtype.ext (show (f (x i)).val = (f (x j)).val from e)]
  by_cases endi : i+1 = n
  · rw [endi,last] at u
    by_cases endj : j+1 = n
    · omega
    have eq := inj (show 0 < n from hn) (show j+1 < n by omega) u
    omega
  by_cases endj : j+1 = n
  · rw [endj,last] at u
    have eq := inj (show i+1 < n by omega) (show 0 < n from hn) u
    omega
  exact Nat.succ.inj (inj (show i+1 < n by omega) (show j+1 < n by omega) u)

theorem if_black (win : Wins .black) :
    ∃ g h, Trace .black g h ∧ Pair .black g h ∧ Blocked .black g h ∧
      (Conflict g h ∨ Switching g h) := by
  obtain ⟨g,h,path,p,stop,_⟩ := halt win .start
  by_cases left : Conflict g h
  · exact ⟨_,_,path,p,stop,.inl left⟩
  by_cases right : Conflict h g
  · exact ⟨_,_,path.flip,p.flip,stop.flip,.inl right⟩
  exact ⟨_,_,path,p,stop,.inr (cycle p stop left right)⟩

end Chess.Tandem
