module

public import ChessPerfectPlay.Chess5154.WinningPolicy

@[expose] public section

/-!
# When only two quiet plies remain before a claim

At clock 99 a winning mover must reset or mate. A defender losing
at that clock has only reset moves, so that board cannot recur from
the reversible past. Clock 98 can still admit a claim on announcement.
-/

namespace Chess.History
open Progress

variable {p q : Position} {m : Ply} {g : Game} {bad : Finset ℕ} {n : ℕ} {c : Color}

theorem decreasing (hl : IsLegalPly p m) :
    material (applyPly p m).board ≤ material p.board := by
  rcases Progress.step hl with h | h <;> omega

theorem strict (hl : IsLegalPly p m) (hr : Resets p m) :
    material (applyPly p m).board < material p.board := by
  have := clock_zero hr
  rcases Progress.step hl with h | h <;> omega

theorem left_before (h : Sequence g) (mem : p ∈ g.previous) :
    ∃ a, IsLegalPly p a ∧ material g.current.board ≤ material (applyPly p a).board := by
  induction h with
  | initial => cases mem
  | @play g a _ hl ih =>
    rcases List.mem_cons.mp mem with eq | past
    · subst p
      exact ⟨a,hl,le_rfl⟩
    obtain ⟨b,hb,le⟩ := ih past
    exact ⟨b,hb,(decreasing hl).trans le⟩

theorem past_stamp (h : Sequence g) (mem : stamp p ∈ stale g.previous) :
    ∃ a, IsLegalPly p a ∧ material g.current.board ≤ material (applyPly p a).board := by
  have pos := mem_stale.mp mem
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.count_pos_iff.mp (by omega :
    0 < (g.previous.map stamp).count (stamp p)))
  obtain ⟨a,leg,le⟩ := left_before h hq
  obtain ⟨hl,same,_⟩ := (stamp_eq.mp eq).follow leg
  rw [same.board] at le
  exact ⟨a,hl,le⟩

theorem outdated (h : Sequence g) (lt : material p.board < material g.current.board) :
    stamp p ∉ stale g.previous := by
  intro mem
  obtain ⟨a,hl,le⟩ := past_stamp h mem
  exact lt.not_ge (le.trans (decreasing hl))

theorem behind (h : Sequence g) (lt : material p.board < material g.current.board)
    (win : Race c bad n p) : Race c (stale g.previous) n p :=
  win.unblock fun _ le mem ↦ (outdated h (lt_of_le_of_lt le lt) mem).elim

theorem end_attack (h : Sequence g) (le : material p.board ≤ material g.current.board)
    (own : p.turn = c) (late : 99 ≤ p.halfmoveClock) (win : Race c bad n p) :
    Race c (stale g.previous) n p := by
  cases win with
  | mate ht => exact (ht own).elim
  | defend ht => exact (ht own).elim
  | @attack k p a ht clock hl next =>
    refine .attack ht clock hl ?_
    by_cases reset : Resets p a
    · exact behind h (lt_of_lt_of_le (strict hl reset) le) next
    have high : 100 ≤ (applyPly p a).halfmoveClock := by rw [clock_succ reset]; omega
    have opp : (applyPly p a).turn ≠ c := by
      change p.turn.other ≠ c
      rw [ht]; exact Cover.apart _
    have only_mate : ∀ {r j}, Race c bad j r → r.turn ≠ c → 100 ≤ r.halfmoveClock →
        IsCheckmate r := by
      intro r j run turn lim
      cases run with
      | mate _ hm => exact hm
      | attack ht => exact (turn ht).elim
      | defend _ clear => exact (clear.1.not_ge lim).elim
    exact .mate opp (only_mate next opp high)

def Added (bad : Finset ℕ) (g : Game) (p : Position) : Prop :=
  stamp p ∈ stale g.previous ∧ stamp p ∉ bad

theorem late_obstacle (h : Sequence g) (opp : g.current.turn ≠ c)
    (late : 98 ≤ g.current.halfmoveClock) (win : CanWin c bad g.current)
    (fail : ¬ CanWin c (stale g.previous) g.current) :
    g.current.halfmoveClock = 98 ∧
    (Added bad g g.current ∨ ∃ a, IsLegalPly g.current a ∧ Added bad g (applyPly g.current a)) := by
  have defend_data {p : Position} {j : ℕ} (tree : Race c bad j p) (turn : p.turn ≠ c)
      (nm : ¬IsCheckmate p) :
      Clear bad p ∧ HasLegalPly p ∧ ∀ a, IsLegalPly p a →
        Clear bad (applyPly p a) ∧ CanWin c bad (applyPly p a) := by
    cases tree with
    | mate => contradiction
    | attack => contradiction
    | defend _ clear moves ok all => exact ⟨clear,moves,fun a ha ↦ ⟨ok a ha,(all a ha).bounded⟩⟩
  obtain ⟨now,moves,all⟩ := defend_data win opp (fun mate ↦ fail (Race.mate opp mate))
  have obstacle : Added bad g g.current ∨
      ∃ a, IsLegalPly g.current a ∧ Added bad g (applyPly g.current a) := by
    by_contra blocked
    apply fail
    refine .defend opp ⟨now.1, fun mem ↦ blocked (.inl ⟨mem,now.2⟩)⟩ moves ?_ ?_
    · exact fun a ha ↦ ⟨(all a ha).1.1,fun mem ↦ blocked (.inr ⟨a,ha,mem,(all a ha).1.2⟩)⟩
    intro a ha
    have tree := (all a ha).2
    by_cases reset : Resets g.current a
    · exact behind h (strict ha reset) tree
    have high : 99 ≤ (applyPly g.current a).halfmoveClock := by rw [clock_succ reset]; omega
    exact end_attack h (decreasing ha) (Color.other_of_ne opp) high tree
  refine ⟨?_,obstacle⟩
  have next (a : Ply) (ha : IsLegalPly g.current a) (free : ¬Resets g.current a) :
      g.current.halfmoveClock = 98 := by
    have bound := (all a ha).1.1
    rw [clock_succ free] at bound
    omega
  rcases obstacle with first | ⟨a,ha,later⟩
  · obtain ⟨a,ha,le⟩ := past_stamp h first.1
    exact next a ha fun reset ↦ (strict ha reset).not_ge le
  exact next a ha fun reset ↦ outdated h (strict ha reset) later.1

end Chess.History
