module

public import ChessPerfectPlay.Chess5154.Play

@[expose] public section

/-!
# Repetition keys and the halfmove clock

The raw en-passant square can differ between two positions with the same key. Only
*legal* en-passant plies count. Even on raw inputs, each legal ply has the same board
effect and the same effect on the clock (increment or reset) in the two positions.
-/

namespace Chess

/-- The previous-move flag that matters to the halfmove clock. -/
def Resets (p : Position) (m : Ply) : Prop :=
  (∃ pc, p.board m.src = some pc ∧ pc.kind = .pawn) ∨ IsCapture p m

theorem clock_zero {p : Position} {m : Ply} (h : Resets p m) :
    (applyPly p m).halfmoveClock = 0 := by
  unfold Resets at h
  simp only [applyPly, ite_eq_left h]

theorem clock_succ {p : Position} {m : Ply} (h : ¬Resets p m) :
    (applyPly p m).halfmoveClock = p.halfmoveClock + 1 := by
  unfold Resets at h
  simp only [applyPly, ite_eq_right h]

def Position.atClock (p : Position) (k : ℕ) : Position := {p with halfmoveClock := k}

@[simp] theorem Position.atClock_self (p : Position) : p.atClock p.halfmoveClock = p := rfl

namespace SamePosition

variable {p q r : Position}

@[refl] theorem refl (p : Position) : SamePosition p p :=
  ⟨fun _ ↦ rfl, rfl, rfl, fun _ ↦ Iff.rfl⟩

@[symm] theorem symm (h : SamePosition p q) : SamePosition q p :=
  ⟨fun s ↦ (h.1 s).symm, h.2.1.symm, h.2.2.1.symm, fun m ↦ (h.2.2.2 m).symm⟩

@[trans] theorem trans (h : SamePosition p q) (k : SamePosition q r) : SamePosition p r :=
  ⟨fun s ↦ (h.1 s).trans (k.1 s), h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1,
    fun m ↦ (h.2.2.2 m).trans (k.2.2.2 m)⟩

theorem of_fields (b : p.board = q.board) (t : p.turn = q.turn)
    (c : p.castlingRights = q.castlingRights) (e : p.enPassantTarget = q.enPassantTarget) :
    SamePosition p q := by
  cases p
  cases q
  simp only at b t c e
  subst_vars
  exact ⟨fun _ ↦ rfl, rfl, rfl, fun _ ↦ Iff.rfl⟩

theorem atClock (p : Position) (k : ℕ) : SamePosition (p.atClock k) p :=
  of_fields rfl rfl rfl rfl

theorem board (h : SamePosition p q) : p.board = q.board := funext h.1

/-- A diagonal pawn move to an empty square cannot be an ordinary move. -/
private theorem must_ep {m : Ply} {pc : Piece} (b : p.board = q.board)
    (hm : PieceMovement p pc m) (he : IsEnPassant q pc m) : IsEnPassant p pc m := by
  have hd := he.2.1.1
  have hn : m.src.file ≠ m.dst.file := by
    intro eq
    simp [fileDistance, eq] at hd
  have hem := he.2.2.2.1
  simp only [PieceMovement, he.1, IsPawnAdvance, IsPawnDoubleAdvance,
    IsPawnCapture, b, hn, hem, false_and, false_or, reduceCtorEq, exists_false, and_false] at hm
  exact hm

private theorem effects {m : Ply} {pc : Piece} (h : SamePosition p q)
    (hl : IsLegalPly p m) (hs : p.board m.src = some pc) (hm : PieceMovement p pc m) :
    IsEnPassant p pc m ↔ IsEnPassant q pc m := by
  refine ⟨fun e ↦ ?_, must_ep h.board hm⟩
  obtain ⟨_, v, hv, ev⟩ := (h.2.2.2 m).mp ⟨hl, pc, hs, e⟩
  rw [← h.1 m.src, hs] at hv
  cases hv
  exact ev

theorem follow {m : Ply} (h : SamePosition p q) (hl : IsLegalPly p m) :
    IsLegalPly q m ∧ SamePosition (applyPly p m) (applyPly q m) ∧
    (Resets p m ↔ Resets q m) := by
  obtain ⟨pc, hs, ht, hn, hd, hp, hm⟩ := hl.1
  have he := h.effects hl hs hm
  have hq := (h.1 m.src).symm.trans hs
  have ab : applyBoard p m = applyBoard q m := by
    cases hc : castleSide? pc m <;> simp only [applyBoard, hs, hq, h.board, hc]
    funext s
    split_ifs <;> tauto
  have t := h.2.1
  have r := h.2.2.1
  constructor
  · refine ⟨⟨pc, hq, ht.trans t, hn, ?_, hp, ?_⟩, ?_⟩
    · simpa only [DestinationAllowed, ← h.board, ← t] using hd
    · simpa only [PieceMovement, IsCastling, h.board, t, r, he] using hm
    · rw [← ab, ← t]
      exact hl.2
  · constructor
    · apply of_fields ab (congrArg Color.other t)
      · simp only [applyPly, nextCastlingRights, h.board, r]
      · simp only [applyPly, nextEnPassantTarget, hs, hq]
        split_ifs <;> first | rfl | (rw [h.board] at *; contradiction)
    · simp [Resets, IsCapture, hs, hq, h.1 m.dst, he]

theorem legal (h : SamePosition p q) (m : Ply) : IsLegalPly p m ↔ IsLegalPly q m :=
  ⟨fun hl ↦ (h.follow hl).1, fun hl ↦ (h.symm.follow hl).1⟩

theorem mate (h : SamePosition p q) : IsCheckmate p ↔ IsCheckmate q := by
  simp only [IsCheckmate, HasLegalPly, h.board, h.2.1, h.legal]

theorem clock_mono {m : Ply} (h : SamePosition p q) (hl : IsLegalPly p m)
    (hc : q.halfmoveClock ≤ p.halfmoveClock) :
    (applyPly q m).halfmoveClock ≤ (applyPly p m).halfmoveClock := by
  have e := (h.follow hl).2.2
  by_cases hr : Resets p m
  · rw [clock_zero hr, clock_zero (e.mp hr)]
  · rw [clock_succ hr, clock_succ (mt e.mpr hr)]
    exact Nat.succ_le_succ hc

end SamePosition

theorem Game.RepeatedAtLeast.previous {g : Game} {n : ℕ} (rep : g.RepeatedAtLeast n)
    (hn : 2 ≤ n) : ∃ p ∈ g.previous, SamePosition p g.current := by
  obtain ⟨f, inj, same⟩ := rep
  have exists_pos : ∃ i, (f i).val ≠ 0 := by
    by_contra! zero
    have bad := inj (show f ⟨0, by omega⟩ = f ⟨1, by omega⟩ from
      Fin.ext ((zero _).trans (zero _).symm))
    exact Nat.zero_ne_one (congrArg Fin.val bad)
  obtain ⟨i, pos⟩ := exists_pos
  have hit := same i
  generalize f i = j at hit pos
  obtain ⟨_ | k, h⟩ := j
  · exact (pos rfl).elim
  · refine ⟨_, List.get_mem g.previous ⟨k, Nat.lt_of_succ_lt_succ h⟩, ?_⟩
    exact hit

end Chess
