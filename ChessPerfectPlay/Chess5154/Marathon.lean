module

public import ChessPerfectPlay.Chess5154.WingBlocks

@[expose] public section

/-!
# Exactly 2,247 consecutive lost wins at full strength from one reachable game
-/

namespace Chess.Small.Wing.Run

/-- A win on the move. A sequence of these consists of blunders,
since every ply passes the move (and a forced win) to the other side. -/
def Winning (g : Game) := WinsFrom g.current.turn g

def lengths (P : Game → Prop) (g : Game) : Set ℕ := { n | ∃ u, Chain P g n u }

theorem construction : ∃ u, Chain Fire here 2247 u ∧ finalTest (state u) = true := by
  have all : From s0 2247 finalTest :=
    stretch0.add (stretch1.add (stretch2.add (stretch3.add (stretch4.add
      (stretch5.add (stretch6.add (stretch7.add (stretch8.add (stretch9.add
      (stretch10.add (stretch11.add (stretch12.add (stretch13.add stretch14)))))))))))))
  exact all here atStart.1 armies opened begins

theorem sharp (P : Game → Prop) (sub : ∀ g, Fire g → P g) :
    IsGreatest (lengths P here) 2247 := by
  obtain ⟨u,proof,_⟩ := construction
  refine ⟨⟨u,proof.map (fun g h ↦ sub g h.test)⟩,?_⟩
  rintro n ⟨v,chain⟩
  exact bound chain

theorem blunders : IsGreatest (lengths Winning here) 2247 :=
  sharp _ (fun _ h ↦ h.2.1)

theorem compressed : IsGreatest (lengths Fire here) 2247 :=
  sharp _ (fun _ h ↦ h)

theorem fullLength : IsGreatest (lengths (fun _ ↦ True) here) 2247 :=
  sharp _ (fun _ _ ↦ trivial)

end Chess.Small.Wing.Run
