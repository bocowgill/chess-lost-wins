module

public import ChessPerfectPlay.Chess5154.FinalClock

@[expose] public section

/-!
# Locating the only possible obstruction to keeping a winning move

If two games have the same 96-position view and a winning action
in one fails in the other, it must be a quiet move at clock 97,
returning at clock 98 to the oldest position in that segment.
-/

namespace Chess.History
open Progress

variable {g h : Game} {p q : Position} {m : Ply} {k : ℕ}

def priorTurn (c : Color) (n : ℕ) : Color := if n % 2 = 0 then c else c.other

theorem turn_prior (c : Color) (n : ℕ) :
    priorTurn c n = priorTurn c.other (n+1) := by
  unfold priorTurn
  rw [Color.other_other]
  split_ifs <;> first | rfl | omega

theorem old_edge (path : Sequence g) (age : k+1 ≤ g.current.halfmoveClock) :
    ∃ p a, IsLegalPly p a ∧ ¬Resets p a ∧ g.previous[k]? = some p ∧
      g.positions[k]? = some (applyPly p a) ∧ p.turn = priorTurn g.current.turn (k+1) := by
  induction path generalizing k with
  | initial => exact (Nat.not_succ_le_zero k age).elim
  | @play g m _ leg ih =>
    change k+1 ≤ (applyPly g.current m).halfmoveClock at age
    have free : ¬ Resets g.current m := by
      intro r; rw [clock_zero r] at age; omega
    rw [clock_succ free] at age
    cases k with
    | zero =>
      refine ⟨g.current,m,leg,free,rfl,rfl,?_⟩
      exact (Color.other_other g.current.turn).symm
    | succ k =>
      obtain ⟨q,a,hl,hr,prev,next,turn⟩ := ih (k := k) (by omega)
      exact ⟨q,a,hl,hr,prev,next,turn.trans (turn_prior _ _)⟩

theorem SameView.entry (v : SameView k g h) {i : ℕ} (lt : i < k) :
    g.previous[i]? = h.previous[i]? := by
  simpa only [List.getElem?_take, ite_eq_left lt] using congrArg (fun xs ↦ xs[i]?) v.2

theorem SameView.hazards (v : SameView k g h) (low : h.current.halfmoveClock ≤ k) :
    risks g = risks h := by
  rw [risks,risks,v.1,(v.mono low).2]

theorem SameView.race (v : SameView k g h) (rg : Sequence g) (rh : Sequence h)
    (low : h.current.halfmoveClock ≤ k) (c : Color) :
    CanWin c (stale g.previous) g.current ↔ CanWin c (stale h.previous) h.current := by
  rw [window c rg, window c rh, v.hazards low, v.1]

theorem oldest (path : Sequence h) (v : SameView k g h)
    (cut : h.current.halfmoveClock = k+1) (entry : h.previous[k]? = some q)
    (le : material p.board ≤ material h.current.board)
    (extra : Added (stale g.previous) h p) : SamePosition q p := by
  have hit := relevant path le extra.1
  rw [risks,cut,List.take_add_one,entry,Option.toList_some,mem_stale,List.map_append,
    List.map_singleton,List.count_append,←v.2] at hit
  have few := mt mem_stale.mpr extra.2
  have sub := ((List.take_sublist k g.previous).map stamp).count_le (stamp p)
  by_contra no
  have ne : stamp q ≠ stamp p := mt stamp_eq.mp no
  rw [List.count_eq_zero_of_not_mem (by simp [ne.symm] : stamp p ∉ [stamp q])] at hit
  omega

structure Return (h : Game) (m : Ply) : Prop where
  legal : IsLegalPly h.current m
  quiet : ¬Resets h.current m
  clock : h.current.halfmoveClock = 97
  hit : stamp (applyPly h.current m) ∈ stale (h.play m).previous
  predecessor : ∃ p a, IsLegalPly p a ∧ ¬Resets p a ∧ SamePosition p (applyPly h.current m) ∧
    h.previous[95]? = some (applyPly p a)

theorem obstruction (rg : Reachable g) (rh : Reachable h) (lg : Live g) (lh : Live h)
    (v : SameView 96 g h) (yes : Good g m) (no : ¬Good h m) :
    Return h m ∧ stamp (applyPly h.current m) ∉ stale (g.play m).previous := by
  have leg : IsLegalPly h.current m := v.1 ▸ yes.1
  have sg := rg.play (ply := m) ⟨lg,yes.1⟩
  have sh := rh.play (ply := m) ⟨lh,leg⟩
  have view := v.play m
  have win := ((wins_iff _ sg).mp yes.2).1
  have opp : (h.play m).current.turn ≠ h.current.turn := Cover.apart _
  have fail : ¬CanWin h.current.turn (stale (h.play m).previous) (h.play m).current :=
    fun hw ↦ no ⟨leg,(wins_iff _ sh).mpr ⟨hw,fun ht ↦ (opp ht).elim⟩⟩
  have high : 98 ≤ (h.play m).current.halfmoveClock := by
    by_contra! low
    apply fail
    rw [v.1] at win
    exact (view.race sg.sequence sh.sequence (by omega) _).mp win
  rw [v.1, view.1] at win
  obtain ⟨clock,diff⟩ := late_obstacle sh.sequence opp high win fail
  obtain ⟨p,a,hl,hr,prev,next,turn⟩ := old_edge (k := 97) sh.sequence (by omega)
  change p.turn = (h.play m).current.turn at turn
  rcases diff with now | ⟨b,hb,later⟩
  · have eq := oldest sh.sequence view clock prev le_rfl now
    have free : ¬Resets h.current m := by
      intro bad
      change (applyPly h.current m).halfmoveClock = _ at clock
      rw [clock_zero bad] at clock
      omega
    change (applyPly h.current m).halfmoveClock = _ at clock
    rw [clock_succ free] at clock
    exact ⟨⟨leg,free,by omega,now.1,p,a,hl,hr,eq,next⟩,now.2⟩
  have eq := oldest sh.sequence view clock prev (decreasing hb) later
  exact (Cover.apart (h.play m).current.turn (eq.2.1.symm.trans turn)).elim

end Chess.History
