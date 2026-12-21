module

public import ChessPerfectPlay.Chess5154.WinningMove
public import ChessPerfectPlay.Chess5154.Window

@[expose] public section

/-!
# Local tests on winning actions

All consequences here use the original game outcomes. No convention about
ending a game at its first possible optional claim is needed.
-/

namespace Chess

variable {g : Game} {c : Color} {m : Ply}

theorem WinsFrom.front (win : WinsFrom c g) (reach : Reachable g) :
    History.Front c g.previous g :=
  ⟨reach.sequence, [], _, rfl, ((History.wins_iff c reach).mp win).1, by simp⟩

theorem WinsFrom.no_claim (win : WinsFrom c g) (reach : Reachable g)
    (turn : g.current.turn ≠ c) (live : Live g) : ¬CanClaimDraw g :=
  (win.front reach).no_claim turn live

namespace History

theorem previous_step (win : WinsFrom c (g.play m)) (reach : Reachable g)
    (leg : IsLegalAction g (.play m)) :
    CanWin c (stale g.previous) (applyPly g.current m) :=
  ((wins_iff _ (reach.play leg)).mp win).1.unblock fun _ _ h ↦ stale_grows g.current g.previous h

theorem attack (reach : Reachable g) (own : g.current.turn = c)
    (leg : IsLegalAction g (.play m)) (win : WinsFrom c (g.play m)) : WinsFrom c g := by
  rw [wins_iff c reach,test_live _ leg.1]
  exact .attack own (Live.clock leg.1) leg.2 (previous_step win reach leg)

theorem defend (reach : Reachable g) (other : g.current.turn ≠ c)
    (live : Live g) (no : ¬ CanClaimDraw g)
    (all : ∀ a, IsLegalPly g.current a → WinsFrom c (g.play a)) : WinsFrom c g := by
  obtain ⟨now,next⟩ := clear_of_no_claim (Finset.Subset.refl _) no
  rw [wins_iff c reach,test_live _ live]
  exact .defend other now live.hasMove next fun a hl ↦ previous_step (all a hl) reach ⟨live,hl⟩

theorem forced (reach : Reachable g) (own : g.current.turn = c) (live : Live g) :
    WinsFrom c g ↔ ∃ m, IsLegalPly g.current m ∧ WinsFrom c (g.play m) := by
  constructor
  · intro win
    obtain ⟨a,leg,next⟩ := win.choose own
    exact ⟨a,leg.2,next⟩
  rintro ⟨a,leg,next⟩
  exact attack reach own ⟨live,leg⟩ next

theorem reply_test (reach : Reachable g) (other : g.current.turn ≠ c) (live : Live g) :
    WinsFrom c g ↔ ¬CanClaimDraw g ∧ ∀ m, IsLegalPly g.current m → WinsFrom c (g.play m) :=
  ⟨fun win ↦ ⟨win.no_claim reach other live,fun _ hl ↦ win.reply other hl⟩,
    fun h ↦ defend reach other live h.1 h.2⟩

end History
end Chess
