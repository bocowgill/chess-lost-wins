module

public import ChessPerfectPlay.Chess5154.Tempo

@[expose] public section

/-!
# A sufficient one-color target for the draw

One fixed two-square pawn reply for Black, against every White opening,
would suffice for *both* no-loss predicates. White plays the single step
on that file and completes it on move two. A single successful opening
against that reply does not suffice. The premise remains open.
-/

namespace Chess.Tempo

open Opening Mirror

theorem transfer (f : BoardIndex) {a : Ply} (ha : a ∈ white) (c : Color) :
    Threat c.other (delayed f a) ↔ Threat c (direct f a) := by
  obtain ⟨_,key,k,_⟩ := matching f ha
  rw [←Mirror.threat (c := c) (p := direct f a)]
  exact ⟨fun h ↦ h.lower key k.ge,fun h ↦ h.lower key.symm k.le⟩

theorem score_transfer (f : BoardIndex) {a : Ply} (ha : a ∈ white) :
    Score.score (delayed f a) = Score.score (direct f a) := by
  obtain ⟨_,key,_⟩ := matching f ha
  conv => rhs; rw [← Mirror.score (direct f a)]
  unfold Score.score
  rw [key.2.1,Threat.cut_same _ key,Threat.cut_same _ key]

/-- A successful second-player reply after a single step forces
a winning first-player position on the transposed pair. -/
theorem reverse_win (f : BoardIndex) {a : Ply} (ha : a ∈ white)
    (h : Threat .black (pair (one f) (mv a))) : Threat .white (direct f a) := by
  apply (transfer f ha .white).mp
  have move := (matching f ha).1
  unfold delayed
  rw [Exec.play_eq]
  cases h with
  | mate _ check => exact (check.2 ⟨_,move⟩).elim
  | attack bad => exact (show Color.white ≠ .black by decide) bad |>.elim
  | defend _ _ _ _ all => exact all _ move

/-- File f is held by Black immediately and independently of White's
first move. Only the first response is fixed. -/
def HoldsFile (f : BoardIndex) : Prop := ∀ a ∈ white, ¬Threat .white (direct f a)

/-- The same test on White's side, with both initial moves prescribed. -/
def HoldsSplit (f : BoardIndex) : Prop :=
  ∀ b ∈ black, ¬Threat .black (Exec.play (pair (one f) b) (two f))

theorem one_test (f : BoardIndex) : HoldsFile f ↔ HoldsSplit f := by
  constructor
  · intro h b hb attack
    have next : Threat .black (delayed f (mv b)) := by
      simpa only [delayed,mv_mv] using attack
    exact h _ (back hb) ((transfer f (back hb) .white).mp next)
  · intro h a ha attack
    exact h _ (reflect ha) ((transfer f ha .white).mpr attack)

/-- Conditional on an entire defensive column. This does not assert
that a column with this property exists. -/
theorem draw_of_file {f : BoardIndex} (h : HoldsFile f) :
    WhiteCanAvoidLoss ∧ BlackCanAvoidLoss := by
  rw [Opening.draw_iff]
  refine ⟨⟨one f,one_mem f,?_⟩,fun a ha ↦ ⟨push f,push_mem f,h a ha⟩⟩
  intro b hb attack
  apply h _ (back hb)
  exact reverse_win f (back hb) (by simpa using attack)

/-- A decisive initial game forces a White winning position in *every*
double-push column, even if the actual winner were Black. -/
theorem necessary (win : Wins .white ∨ Wins .black) (f : BoardIndex) :
    ∃ a ∈ white, Threat .white (direct f a) := by
  by_contra! zero
  have draw := draw_of_file (f := f) zero
  rcases win with w | b
  · exact w.excludes (black_avoids.mp draw.2)
  exact b.excludes (white_avoids.mp draw.1)

/-- Even a winning Black strategy could not rely on one fixed
double-push reply against just these two initial pawn moves. -/
theorem cannot_win_both (f : BoardIndex) :
    ¬Threat .black (direct f (one f)) ∨ ¬Threat .black (direct f (mv (push f))) := by
  by_cases h : Threat .black (direct f (one f))
  · have yes := reverse_win f (back (push_mem f)) (by simpa only [direct,mv_mv] using h)
    exact .inr yes.exclusive
  exact .inl h

theorem if_black_wins (win : Wins .black) (f : BoardIndex) :
    ∃ a ∈ white, Threat .black (pair (one f) (mv a)) ∧ Threat .white (direct f a) := by
  obtain ⟨b,hb,t⟩ := black_attack.mp ((Threat.wins_iff _).mp win) _ (one_mem f)
  have eq : Threat .black (pair (one f) (mv (mv b))) := by simpa using t
  exact ⟨_,back hb,eq,reverse_win f (back hb) eq⟩

end Chess.Tempo
