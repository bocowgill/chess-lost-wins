module

public import ChessPerfectPlay.Chess5154.Opening

@[expose] public section

/-!
# Exact opening obligations
-/

namespace Chess.Opening

private theorem attack {c : Color} {p : Position} (ht : p.turn = c)
    (hc : p.halfmoveClock < 100) :
    Threat c p ↔ ∃ m, IsLegalPly p m ∧ Threat c (applyPly p m) := by
  constructor
  · intro h
    cases h with
    | mate | defend => contradiction
    | attack _ _ hl child => exact ⟨_, hl, child⟩
  · rintro ⟨m, hm, hw⟩
    exact .attack ht hc hm hw

private theorem defense {c : Color} {p : Position} (ht : p.turn ≠ c)
    (hc : p.halfmoveClock < 99) (hm : HasLegalPly p) :
    Threat c p ↔ ∀ m, IsLegalPly p m → Threat c (applyPly p m) := by
  constructor
  · intro h
    cases h with
    | mate _ hmate => exact (hmate.2 hm).elim
    | attack => contradiction
    | defend _ _ _ _ all => exact all
  · intro all
    refine .defend ht (by omega) hm ?_ all
    intro m hl
    rcases Progress.step hl with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

private theorem first_move : HasLegalPly initialPosition :=
  ⟨_, (first_iff _).mpr List.mem_cons_self⟩

private theorem reply_move {a : Ply} (ha : a ∈ white) :
    HasLegalPly (applyPly initialPosition a) :=
  ⟨_, (reply_iff ha _).mpr List.mem_cons_self⟩

private theorem first_clock {a : Ply} (ha : a ∈ white) :
    (applyPly initialPosition a).halfmoveClock < 99 := by
  have init : initialPosition.halfmoveClock = 0 := rfl
  rcases Progress.step ((first_iff _).mpr ha) with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

theorem white_attack :
    Threat .white initialPosition ↔ ∃ a ∈ white, ∀ b ∈ black, Threat .white (pair a b) := by
  rw [attack (c := .white) (p := initialPosition) rfl (by decide)]
  simp_rw [first_iff]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [defense (c := .white) (by change Color.black ≠ .white; decide) (first_clock ha) (reply_move ha)]
  simp only [reply_iff ha, pair, Exec.play_eq]

theorem black_attack :
    Threat .black initialPosition ↔ ∀ a ∈ white, ∃ b ∈ black, Threat .black (pair a b) := by
  rw [defense (by decide) (by decide) first_move]
  simp_rw [first_iff]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro ha
  rw [attack (c := .black) rfl (lt_trans (first_clock ha) (by decide))]
  simp only [reply_iff ha, pair, Exec.play_eq]

theorem white_defense :
    WhiteCanAvoidLoss ↔ ∃ a ∈ white, ∀ b ∈ black, ¬Threat .black (pair a b) := by
  rw [white_avoids, show Avoids .white ↔ _ from Threat.avoids_iff .black, black_attack]
  push Not
  rfl

theorem black_defense :
    BlackCanAvoidLoss ↔ ∀ a ∈ white, ∃ b ∈ black, ¬Threat .white (pair a b) := by
  rw [black_avoids, show Avoids .black ↔ _ from Threat.avoids_iff .white, white_attack]
  push Not
  rfl

theorem draw_iff :
    WhiteCanAvoidLoss ∧ BlackCanAvoidLoss ↔
      (∃ a ∈ white, ∀ b ∈ black, ¬Threat .black (pair a b)) ∧
      (∀ a ∈ white, ∃ b ∈ black, ¬Threat .white (pair a b)) :=
  and_congr white_defense black_defense

end Chess.Opening
