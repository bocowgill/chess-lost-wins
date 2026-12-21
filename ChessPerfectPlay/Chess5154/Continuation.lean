module

public import ChessPerfectPlay.Chess5154.Shortest

@[expose] public section

/-!
# Exact continuation values with frozen repetition hazards

At a reachable starting history use only the current position, the set
of keys seen twice in the strict past and one automatic-draw test.
The reduced game never adds to this set.
-/

namespace Chess.History

variable {old : List Position} {c : Color} {g : Game}

theorem stale_grows (p : Position) (xs : List Position) : stale xs ⊆ stale (p :: xs) := by
  intro z h
  rw [mem_stale] at h ⊢
  rw [List.map_cons,List.count_cons]
  omega

theorem clear_of_no_claim {bad : Finset ℕ} (sub : bad ⊆ stale g.previous)
    (absent : ¬CanClaimDraw g) : Clear bad g.current ∧
      ∀ m, IsLegalPly g.current m → Clear bad (applyPly g.current m) := by
  refine ⟨⟨Nat.lt_of_not_ge (fun hc ↦ absent (.inr (.inl hc))), ?_⟩,?_⟩
  · exact fun hb ↦ absent (.inl (.inl (three.mpr (sub hb))))
  intro m hm
  refine ⟨Nat.lt_of_not_ge (fun hc ↦ absent (.inr (.inr ⟨m,hm,hc⟩))),?_⟩
  exact fun hb ↦ absent (.inl (.inr ⟨m,hm,three.mpr
    (stale_grows g.current g.previous (sub hb))⟩))

def Hold (c : Color) (bad : Finset ℕ) (g : Game) : Prop :=
  bad ⊆ stale g.previous ∧ ¬CanWin c bad g.current

theorem defend_zone (c : Color) (bad : Finset ℕ) :
    Zone c.other (fun o ↦ o ≠ .win c) (Hold c bad) := by
  constructor
  · intro g o hi ha
    cases ha with
    | checkmate mate =>
      intro eq
      have ne : g.current.turn ≠ c := by
        have ht := Outcome.win.inj eq
        intro bad
        rw [bad] at ht
        cases c <;> contradiction
      exact hi.2 (Race.mate ne mate)
    | _ => exact fun h ↦ by contradiction
  · intro g hi live ht
    by_cases claim : CanClaimDraw g
    · exact ⟨.claimDraw, ⟨live,claim⟩, fun h ↦ by contradiction⟩
    obtain ⟨ok,quiet⟩ := clear_of_no_claim hi.1 claim
    have ne : g.current.turn ≠ c := by rw [ht]; cases c <;> decide
    have escape : ∃ m, IsLegalPly g.current m ∧ ¬CanWin c bad (applyPly g.current m) := by
      by_contra! next
      exact hi.2 (.defend ne ok live.hasMove quiet next)
    obtain ⟨m, hm, safe⟩ := escape
    exact ⟨.play m, ⟨live, hm⟩, hi.1.trans (stale_grows _ _), safe⟩
  · intro g a hi hn hl
    cases a with
    | claimDraw => exact fun h ↦ by contradiction
    | play m =>
      have own : g.current.turn = c := by
        have turn := congrArg Color.other (Color.other_of_ne hn)
        simpa using turn
      exact ⟨hi.1.trans (stale_grows _ _), fun hw ↦ hi.2 (.attack own hl.live.clock hl.2 hw)⟩

/-- The single bit handles a fifth occurrence inherited by the moving attacker.
The defender's fivefold case at a nonmate is already blocked by the threefold test. -/
def Test (c : Color) (g : Game) : Prop :=
  CanWin c (stale g.previous) g.current ∧ (g.current.turn = c → ¬g.RepeatedAtLeast 5)

theorem avoids (reach : Reachable g) (no : ¬Test c g) : AvoidsFrom c.other g := by
  by_cases yes : CanWin c (stale g.previous) g.current
  · have fail : ¬(g.current.turn = c → ¬g.RepeatedAtLeast 5) := fun h ↦ no ⟨yes,h⟩
    push Not at fail
    obtain ⟨ht,rep⟩ := fail
    refine ⟨fallback, fallback_legal _, ?_⟩
    intro w b _ _ _
    rw [Color.other_other]
    by_cases mate : IsCheckmate g.current
    · refine ⟨_,.automatic (.checkmate mate),?_⟩
      rw [ht]; cases c <;> decide
    exact ⟨_,.automatic (.fivefoldRepetition mate rep),by simp⟩
  have h := (defend_zone c (stale g.previous)).sound reach ⟨Finset.Subset.refl _, yes⟩
  unfold AvoidsFrom
  rw [Color.other_other]
  exact h

theorem exclusive (h : WinsFrom c g) : ¬AvoidsFrom c.other g :=
  WinsFrom.excludes (by simpa using h)

theorem wins_iff (c : Color) (reach : Reachable g) : WinsFrom c g ↔ Test c g := by
  refine ⟨fun w ↦ ?_,fun h ↦ wins reach h.1 h.2⟩
  exact Classical.byContradiction fun no ↦ exclusive w (avoids reach no)

theorem avoids_iff (c : Color) (reach : Reachable g) : AvoidsFrom c.other g ↔ ¬Test c g :=
  ⟨fun ha yes ↦ exclusive ((wins_iff c reach).mpr yes) ha, avoids reach⟩

theorem determined (c : Color) (reach : Reachable g) :
    AvoidsFrom c.other g ↔ ¬WinsFrom c g := by
  rw [avoids_iff c reach,wins_iff c reach]

theorem test_live (c : Color) (live : Live g) :
    Test c g ↔ CanWin c (stale g.previous) g.current :=
  ⟨And.left,fun h ↦ ⟨h, fun _ rep ↦ live ⟨_,.fivefoldRepetition
    (fun hm ↦ live ⟨_,.checkmate hm⟩) rep⟩⟩⟩

theorem transfer {h : Game} (c : Color) (rg : Reachable g) (rh : Reachable h)
    (lg : Live g) (lh : Live h) (eq : SamePosition g.current h.current)
    (clk : h.current.halfmoveClock ≤ g.current.halfmoveClock)
    (sub : stale h.previous ⊆ stale g.previous)
    (win : WinsFrom c g) : WinsFrom c h := by
  rw [wins_iff c rg,test_live c lg] at win
  rw [wins_iff c rh,test_live c lh]
  exact ((Race.lower win eq clk).unblock fun _ _ ↦ @sub _).bounded

end Chess.History
