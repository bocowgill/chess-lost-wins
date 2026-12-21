module

public import ChessPerfectPlay.Chess5154.Score
public import ChessPerfectPlay.Chess5154.Search

@[expose] public section

/-!
# A single policy with a repetition key and one claim bit

The code is finite but its running time is not claimed to be practical. It exposes
what has to be computed, and which parts of a history can influence the action.
-/

namespace Chess.Exec

theorem complete (c : Color) (p : Position) :
    search c (Progress.budget 100 p) p = true ↔ Threat c p :=
  (search_iff ..).trans ⟨Within.threat, Threat.bounded⟩

/-- A brute-force way to compute a threshold. More efficient certificates can use
the local equations instead. -/
def threshold (c : Color) (p : Position) : ℕ :=
  Nat.findGreatest (fun n ↦ n = 0 ∨
    let q := p.atClock (n - 1)
    search c (Progress.budget 100 q) q = true) 101

theorem threshold_eq (c : Color) (p : Position) : threshold c p = Threat.cut c p := by
  unfold threshold
  rw [Nat.findGreatest_eq_iff]
  simp only [complete]
  classical
  exact Nat.findGreatest_eq_iff.mp (show
    Nat.findGreatest (fun n ↦ n = 0 ∨ Threat c (p.atClock (n - 1))) 101 = Threat.cut c p from rfl)

def evaluate (p : Position) : ℤ :=
  (threshold p.turn p : ℤ) - threshold p.turn.other p

theorem evaluate_eq : evaluate = Score.score := by
  funext p
  simp only [evaluate, Score.score, threshold_eq]

/-- Take the first maximizing legal move. Ties do not depend on the clock or the history. -/
def pick (p : Position) : Ply :=
  ((moves p).find? fun m ↦ decide (evaluate p ≤ Score.offer evaluate p m)).getD
    ⟨⟨0,0⟩, ⟨0,0⟩, none⟩

theorem pick_optimal {p : Position} (hm : HasLegalPly p) :
    IsLegalPly p (pick p) ∧ Score.offer Score.score p (pick p) = Score.score p := by
  obtain ⟨m, hl, hk⟩ := Score.equations.attain p hm
  unfold pick
  rw [evaluate_eq]
  let good := fun a ↦ decide (Score.score p ≤ Score.offer Score.score p a)
  have hex : ((moves p).find? good).isSome := List.find?_isSome.mpr
    ⟨m, (mem_moves _ _).mpr hl, decide_eq_true hk⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hex
  have legal := (mem_moves _ _).mp (List.mem_of_find?_eq_some ha)
  have gooda : Score.score p ≤ Score.offer Score.score p a :=
    of_decide_eq_true (show good a = true from List.find?_some ha)
  rw [show (moves p).find? (fun a ↦ decide (Score.score p ≤ Score.offer Score.score p a))
    = some a from ha, Option.getD_some]
  exact ⟨legal, (Score.equations.upper p a legal).antisymm gooda⟩

theorem moves_same {p q : Position} (h : SamePosition p q) : moves p = moves q := by
  have eq : candidates p = candidates q := by
    funext x
    simp only [candidates, h.board, h.2.1]
  unfold moves
  rw [eq]
  apply List.filter_congr
  exact fun m _ ↦ Bool.eq_iff_iff.mpr (by simp only [legal_iff, h.legal])

theorem offer_same {p q : Position} (h : SamePosition p q)
    {m : Ply} (hl : IsLegalPly p m) :
    Score.offer Score.score p m = Score.offer Score.score q m := by
  have eq := h.follow hl
  have reset_eq : reset p m = reset q m :=
    Bool.eq_iff_iff.mpr (by simp only [reset_iff, eq.2.2])
  simp only [Score.offer, reset_eq, play_eq, Score.equations.key eq.2.1]

theorem pick_same {p q : Position} (h : SamePosition p q) : pick p = pick q := by
  unfold pick
  rw [evaluate_eq, ← moves_same h]
  congr 1
  apply List.find?_congr
  intro m hm
  rw [Score.equations.key h, offer_same h ((mem_moves ..).mp hm)]

/-- The only history-dependent bit read by the policy. It includes an intended move. -/
def claimable (p : Position) : Bool :=
  decide (100 ≤ p.halfmoveClock) ||
    (moves p).any fun m ↦ decide (100 ≤ (play p m).halfmoveClock)

theorem claimable_iff (g : Game) : claimable g.current = true ↔ CanClaimFiftyMove g := by
  simp [claimable, CanClaimFiftyMove]

def policy (g : Game) : Action :=
  if claimable g.current && decide (evaluate g.current ≤ 0) then .claimDraw
  else .play (pick g.current)

theorem policy_same {g j : Game} (key : SamePosition g.current j.current)
    (bit : claimable g.current = claimable j.current) : policy g = policy j := by
  unfold policy
  rw [evaluate_eq, Score.equations.key key, pick_same key, bit]

theorem policy_legal (c : Color) : IsLegalStrategy c policy := by
  intro g _ _ live
  change Live g at live
  unfold policy
  split
  · rename_i h
    exact ⟨live, .inr ((claimable_iff _).mp (Bool.and_eq_true_iff.mp h).1)⟩
  · exact ⟨live, (pick_optimal live.hasMove).1⟩

end Chess.Exec
