module

public import ChessPerfectPlay.Chess5154.Recapture

@[expose] public section

/-!
# A two-knight defensive formation

Black's prescribed men are Bc8, Qd8, Ke8, Bf8, Rh8, five pawns c7 through g7,
Nc6 and Nh6. The additional vacancy on g8 lets the rook cover f8. The reflected
formation works for White. All other squares may be arbitrary, subject to there
being no other friendly king and no current checking knight.
-/

namespace Chess.Cover

open Exec Shelter

/-- Ranks in a diagram with the defender at the top. -/
def row (c : Color) (s : Square) : ℕ :=
  if c == .black then s.rank.val else 7 - s.rank.val

def cell (c : Color) (f r : Fin 8) : Square :=
  ⟨f, if c == .black then r else ⟨7 - r.val, by omega⟩⟩

def grid (c : Color) : Mask := fun s ↦
  match s.file.val, row c s with
  | 2, 7 | 5, 7 => some (some ⟨c, .bishop⟩)
  | 3, 7 => some (some ⟨c, .queen⟩)
  | 4, 7 => some (some ⟨c, .king⟩)
  | 6, 7 => some none
  | 7, 7 => some (some ⟨c, .rook⟩)
  | 2, 6 | 3, 6 | 4, 6 | 5, 6 | 6, 6 => some (some ⟨c, .pawn⟩)
  | 2, 5 | 7, 5 => some (some ⟨c, .knight⟩)
  | _, _ => none

theorem domestic (c : Color) : Domestic (grid c) c := by
  constructor
  · intro s v h
    unfold grid at h
    split at h <;> cases h <;> rfl
  · intro side
    cases c <;> cases side <;> decide

private theorem fortified (c : Color) (s : Square) (hw : s ∈ wall c) :
    ∃ v, grid c s = some (some v) ∧ v.color = c := by
  cases c <;> simp [wall] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,rfl⟩

private def reserve (c : Color) (y : Square) : Square :=
  match y.file.val, row c y with
  | 3, 7 | 4, 6 => cell c 2 5
  | 5, 7 => cell c 7 7
  | 3, 6 => cell c 2 7
  | 5, 6 => cell c 7 5
  | 2, 6 => cell c 3 7
  | 6, 6 => cell c 5 7
  | 3, 5 => cell c 2 6
  | _, _ => cell c 6 6

instance formationDecision1 (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment StrictlyBetween
  infer_instance

instance formationDecision2 (b : Board) (x y : Square) : Decidable (PathClear b x y) :=
  decidable_of_iff ((squares.all fun s ↦
    decide (OnOpenSegment x y s → b s = none)) = true) (by simp [PathClear, imp_iff_not_or])

instance formationDecision3 (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance formationDecision4 (b : Board) (pc : Piece) (x y : Square) :
    Decidable (PieceAttacks b pc x y) := by
  unfold PieceAttacks
  cases pc.kind <;> simp only <;> infer_instance

private def verify (c : Color) (y : Square) : Bool :=
  let x := reserve c y
  ((grid c x).join).any fun pc ↦
    decide (pc.kind ≠ .king ∧ x ≠ y) &&
    promotionOK pc ⟨x,y,none⟩ &&
    decide (PieceAttacks (dense (grid c)) pc x y) &&
    screen ((grid c).shift x y pc) c

set_option maxHeartbeats 4000000 in
private theorem tests (c : Color) : ((zone c).all (verify c)) = true := by
  cases c <;> decide +kernel

theorem covered (c : Color) {y : Square} (hy : y ∈ zone c) :
    ∃ x pc, Answer (grid c) c y x pc := by
  have ok := List.all_eq_true.mp (tests c) y hy
  unfold verify at ok
  let x := reserve c y
  obtain ⟨pc, hv, hc⟩ := (Option.any_eq_true ..).mp ok
  have h : grid c x = some (some pc) := by
    change (grid c x).join = some pc at hv
    cases he : grid c x <;> simp [he] at hv ⊢
    exact hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, promotion_iff] at hc
  exact ⟨x, pc, h, (domestic c).ours _ _ h, hc.1.1.1.1, hc.1.1.1.2,
    hc.1.1.2, hc.1.2, hc.2⟩

structure Formed (p : Position) : Prop where
  home : Home p.turn.other p.board
  clear : Clear p.turn.other p.board
  men : Fits (grid p.turn.other) p.board
  ep : p.enPassantTarget = none

variable {p : Position} {m : Ply}

theorem Formed.intact (h : Formed p) : Intact p.turn.other p.board := by
  refine ⟨h.home, ?_, h.clear⟩
  intro s hw
  obtain ⟨v,hv,hc⟩ := fortified _ _ hw
  exact ⟨v,h.men _ _ hv,hc⟩

theorem Formed.retake (h : Formed p) (hl : IsLegalPly p m) (hy : m.dst ∈ zone p.turn.other) :
    ∃ x, IsLegalPly (applyPly p m) ⟨x,m.dst,none⟩ := by
  obtain ⟨x, pc, cert⟩ := covered _ hy
  exact ⟨x, cert.reply (h.men.after (domestic _) (Ne.symm (apart _)) h.ep hl.1)
    h.home h.clear hl⟩

/-- Completely independent of the enemy's strategy, strength and ability to promote. -/
theorem Formed.no_mate (h : Formed p) (hl : IsLegalPly p m) : ¬IsCheckmate (applyPly p m) := by
  intro mate
  obtain ⟨_, ha⟩ := h.retake hl (check_zone h.intact h.ep hl mate.1)
  exact mate.2 ⟨_,ha⟩

theorem Formed.last (h : Formed p) : ¬Within p.turn 1 p := by
  intro tree
  obtain ⟨_, m, hl, win⟩ := (Within.attack_iff rfl).mp tree
  exact h.no_mate hl (Within.zero_iff.mp win).2

end Chess.Cover
