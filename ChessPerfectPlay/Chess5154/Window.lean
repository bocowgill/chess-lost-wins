module

public import ChessPerfectPlay.Chess5154.Continuation

@[expose] public section

/-!
# Discarding old history before the last pawn move or capture

A hazard that could matter has exactly the current material potential.
In the last reversible segment no window of four consecutive positions
has a duplicate. In particular no history is needed for clocks 0 to 4.
-/

namespace Chess.History

open Progress

def risks (g : Game) := stale (g.previous.take g.current.halfmoveClock)

variable {g h : Game} {c : Color} {p : Position}

theorem risks_sub (g : Game) : risks g ⊆ stale g.previous := by
  intro z hz
  rw [risks, mem_stale] at hz
  rw [mem_stale]
  exact hz.trans (((List.take_sublist _ _).map stamp).count_le _)

theorem older (path : Sequence g) (mem : p ∈ g.previous.drop g.current.halfmoveClock) :
    material g.current.board < material p.board := by
  obtain ⟨⟨i,hi⟩,eq⟩ := List.mem_iff_get.mp mem
  rw [List.length_drop] at hi
  let j : Fin g.positions.length := ⟨g.current.halfmoveClock+i+1,by
    rw [Game.positions,List.length_cons]; omega⟩
  have hit : g.positions.get j = p := by
    simp only [Game.positions,j,List.get_eq_getElem,List.getElem_cons_succ]
    simpa only [List.get_eq_getElem,List.getElem_drop] using eq
  have hd := path.distance j
  rw [hit] at hd
  dsimp only [j] at hd
  omega

theorem relevant (path : Sequence g) (le : material p.board ≤ material g.current.board)
    (hz : stamp p ∈ stale g.previous) : stamp p ∈ risks g := by
  have drop : stamp p ∉ (g.previous.drop g.current.halfmoveClock).map stamp := by
    intro hit
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    have high := older path hq
    rw [(stamp_eq.mp eq).board] at high
    exact high.not_ge le
  rw [mem_stale] at hz
  rw [risks,mem_stale]
  conv at hz =>
    rhs
    arg 2
    arg 2
    rw [← List.take_append_drop g.current.halfmoveClock g.previous]
  rw [List.map_append,List.count_append,List.count_eq_zero_of_not_mem drop,add_zero] at hz
  exact hz

theorem window (c : Color) (path : Sequence g) :
    CanWin c (stale g.previous) g.current ↔ CanWin c (risks g) g.current :=
  ⟨fun h ↦ Race.unblock h fun _ _ ↦ @risks_sub g _, fun h ↦ Race.unblock h fun _ ↦ relevant path⟩

theorem window_transfer (c : Color) (rg : Reachable g) (rh : Reachable h)
    (lg : Live g) (lh : Live h) (eq : SamePosition g.current h.current)
    (clk : h.current.halfmoveClock ≤ g.current.halfmoveClock)
    (sub : risks h ⊆ risks g)
    (win : WinsFrom c g) : WinsFrom c h := by
  rw [wins_iff c rg,test_live c lg,window c rg.sequence] at win
  rw [wins_iff c rh,test_live c lh,window c rh.sequence]
  exact ((Race.lower win eq clk).unblock fun _ _ ↦ @sub _).bounded

theorem distinct (path : Sequence g) (small : g.current.halfmoveClock ≤ 4) :
    ((g.previous.take g.current.halfmoveClock).map stamp).Nodup := by
  let xs := (g.previous.take g.current.halfmoveClock).map stamp
  have bound (i : Fin xs.length) : i.val < g.current.halfmoveClock ∧ i.val < g.previous.length := by
    simpa [xs] using i.isLt
  let j : Fin xs.length → Fin g.positions.length :=
    fun i ↦ ⟨i.val+1, by rw [Game.positions,List.length_cons]; exact Nat.succ_lt_succ (bound i).2⟩
  have eq (i : Fin xs.length) : xs.get i = stamp (g.positions.get (j i)) := by
    simp only [xs,j,List.get_eq_getElem,List.getElem_map,List.getElem_take,
      Game.positions,List.getElem_cons_succ]
  apply List.nodup_iff_injective_get.mpr
  change Function.Injective xs.get
  intro a b he
  rw [eq,eq,stamp_eq] at he
  have := bound a; have := bound b
  have jj : j a = j b := by
    rcases le_total (j a).val (j b).val with le|le
    · exact path.separated le he (by dsimp [j]; omega)
    exact (path.separated le he.symm (by dsimp [j]; omega)).symm
  have e := congrArg Fin.val jj
  dsimp only [j] at e
  exact Fin.ext (by omega)

theorem empty (path : Sequence g) (small : g.current.halfmoveClock ≤ 4) : risks g = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  have := List.nodup_iff_count_le_one.mp (distinct path small) z
  rw [risks,mem_stale] at hz
  omega

theorem short (c : Color) (reach : Reachable g) (small : g.current.halfmoveClock ≤ 4) :
    WinsFrom c g ↔ Threat c g.current := by
  rw [wins_iff c reach,Test,window c reach.sequence,empty reach.sequence small]
  refine ⟨fun h ↦ Race.threat h.1 (by omega),fun h ↦ ⟨empty_of_threat h, ?_⟩⟩
  intro _ rep
  have := reach.sequence.clock_min rep
  omega

theorem short_safe (c : Color) (reach : Reachable g) (small : g.current.halfmoveClock ≤ 4) :
    AvoidsFrom c.other g ↔ ¬Threat c g.current := by
  rw [determined c reach,short c reach small]

theorem count_budget (xs : List ℕ) (s : Finset ℕ) : ∑ z ∈ s, xs.count z ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,Finset.sum_ite_eq,
      List.length_cons]
    split <;> omega

theorem size (g : Game) : 2 * (risks g).card ≤ g.current.halfmoveClock := by
  let xs := (g.previous.take g.current.halfmoveClock).map stamp
  have two (z) (hz : z ∈ risks g) : 2 ≤ xs.count z := mem_stale.mp hz
  calc
    _ = ∑ _z ∈ risks g, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ risks g, xs.count z := Finset.sum_le_sum two
    _ ≤ xs.length := count_budget _ _
    _ ≤ _ := by simp [xs]

end Chess.History
