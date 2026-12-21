module

public import ChessPerfectPlay.Chess5154.Frozen

@[expose] public section

/-!
# Progress in the frozen chess model

Count each non-king once, and each pawn once more per rank still to go. A pawn move or
capture decreases this sum. All other plays use one tick of the automatic draw clock.
The argument works for raw positions, without a reachability assumption.
-/

namespace Chess
namespace Progress

open Finset

/-- The maximum number of future pawn moves and captures charged to this square. -/
def weight (s : Square) : Option Piece → ℕ
  | none => 0
  | some ⟨_, .king⟩ => 0
  | some ⟨.white, .pawn⟩ => 1 + (7 - s.rank.val)
  | some ⟨.black, .pawn⟩ => 1 + s.rank.val
  | some _ => 1

/-- An upper bound on the number of future plies that reset the halfmove clock. -/
def material (b : Board) : ℕ := ∑ s, weight s (b s)

private theorem compare_pair (b b' : Board) (x y : Square) (k : ℕ) (hne : x ≠ y)
    (pair : weight x (b' x) + weight y (b' y) + k ≤ weight x (b x) + weight y (b y))
    (rest : ∀ s, s ≠ x → s ≠ y → weight s (b' s) ≤ weight s (b s)) :
    material b' + k ≤ material b := by
  have splitAt (a : Board) :
      material a = weight x (a x) + (weight y (a y) +
        ∑ s ∈ (univ.erase x).erase y, weight s (a s)) := by
    have hy : y ∈ univ.erase x := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    rw [← show (∑ s : Square, weight s (a s)) = material a from rfl,
      ← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ hy]
  have hr : (∑ s ∈ (univ.erase x).erase y, weight s (b' s)) ≤
      ∑ s ∈ (univ.erase x).erase y, weight s (b s) :=
    sum_le_sum fun s hs ↦ rest s (mem_erase.mp (mem_erase.mp hs).2).1 (mem_erase.mp hs).1
  rw [splitAt b, splitAt b']
  omega

theorem no_promotion {pc : Piece} {m : Ply} (h : ValidPromotion pc m)
    (hn : pc.kind ≠ .pawn) : m.promotion = none := by
  simpa [ValidPromotion, hn] using h

private theorem weight_nonpawn (pc : Piece) (h : pc.kind ≠ .pawn) (x y : Square) :
    weight x (some pc) = weight y (some pc) := by
  obtain ⟨c,k⟩ := pc
  cases k <;> first | rfl | exact (h rfl).elim

private theorem weight_capture (p : Position) (m : Ply) (hd : DestinationAllowed p m)
    (hc : p.board m.dst ≠ none) : 0 < weight m.dst (p.board m.dst) := by
  unfold DestinationAllowed at hd
  cases he : p.board m.dst with
  | none => contradiction
  | some v =>
    rw [he] at hd
    obtain ⟨c,k⟩ := v
    cases c <;> cases k <;> simp_all [weight]

private theorem pawn_direction {p : Position} {c : Color} {m : Ply}
    (h : PieceMovement p ⟨c, .pawn⟩ m) :
    (c = .white ∧ m.src.rank.val < m.dst.rank.val) ∨
    (c = .black ∧ m.dst.rank.val < m.src.rank.val) := by
  cases c <;>
    simp only [PieceMovement, IsPawnAdvance, IsPawnDoubleAdvance, IsPawnCapture,
      IsEnPassant, PawnAttacks] at h <;>
    rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h₁, h₂⟩ | ⟨⟨_, h⟩, _⟩ | ⟨_, ⟨_, h⟩, _⟩ <;>
    simp_all <;> omega

private theorem pawn_weight {p : Position} {c : Color} {m : Ply}
    (h : PieceMovement p ⟨c, .pawn⟩ m) (hp : ValidPromotion ⟨c, .pawn⟩ m) :
    weight m.dst (some (movedPiece ⟨c, .pawn⟩ m)) < weight m.src (some ⟨c, .pawn⟩) := by
  have hd := pawn_direction h
  have alt : m.promotion = none ∨
      ∃ k, m.promotion = some k ∧ k ≠ .king ∧ k ≠ .pawn := by
    cases c <;> simp only [ValidPromotion, true_and] at hp <;>
      split_ifs at hp <;> first | exact .inl hp | exact .inr hp
  rcases alt with hpr | ⟨k, hpr, hk, hn⟩
  · cases c <;> simp_all [movedPiece, weight]
    omega
  · cases c <;> cases k <;> simp_all [movedPiece, weight] <;> omega

/-- The detector used by the board update is sound on movement-checked plies. -/
theorem castle_info {p : Position} {m : Ply} {pc : Piece} {side : CastleSide}
    (hc : castleSide? pc m = some side) (hm : PieceMovement p pc m) :
    pc.kind = .king ∧ m.src = kingHome pc.color ∧
    m.dst = castleKingDestination pc.color side ∧
    p.board (rookHome pc.color side) = some ⟨pc.color, .rook⟩ ∧
    p.board m.dst = none := by
  have shape : pc.kind = .king ∧ m.src = kingHome pc.color ∧
      m.dst = castleKingDestination pc.color side := by
    unfold castleSide? at hc
    split at hc
    · contradiction
    · rename_i hk
      have h := not_ne_iff.mp hk
      split at hc
      · rename_i he
        cases hc
        exact ⟨h, he⟩
      · split at hc
        · rename_i he
          cases hc
          exact ⟨h, he⟩
        · contradiction
  obtain ⟨hk, hs, hd⟩ := shape
  refine ⟨hk, hs, hd, ?_⟩
  simp only [PieceMovement, hk] at hm
  rcases hm with h | ⟨t, he, _, ht, _, hr, hclear, _⟩
  · rw [hs, hd] at h
    have dist : ∀ (c : Color) (s : CastleSide),
        ¬fileDistance (kingHome c) (castleKingDestination c s) ≤ 1 := by
      intro c s
      cases c <;> cases s <;> unfold fileDistance <;> decide
    exact (dist pc.color side h.1).elim
  · have eq : pc.color = p.turn := congrArg Piece.color he
    rw [← eq] at ht hr hclear
    have hinj : ∀ c, Function.Injective (castleKingDestination c) := by
      intro c a b
      cases c <;> cases a <;> cases b <;> decide
    have et := hinj pc.color (ht.symm.trans hd)
    subst t
    refine ⟨hr, hclear _ ?_⟩
    rw [hs, hd]
    have between : ∀ (c : Color) (s : CastleSide), OnOpenSegment (kingHome c)
        (rookHome c s) (castleKingDestination c s) := by
      intro c s
      right
      left
      cases c <;> cases s <;> unfold StrictlyBetween <;> decide
    exact between _ _

private theorem castle_material {p : Position} {m : Ply} {pc : Piece} {side : CastleSide}
    (hs : p.board m.src = some pc) (hc : castleSide? pc m = some side)
    (hm : PieceMovement p pc m) (hp : ValidPromotion pc m) :
    material (applyBoard p m) ≤ material p.board ∧
      (applyPly p m).halfmoveClock = p.halfmoveClock + 1 := by
  obtain ⟨hk, src, dst, hr, hem⟩ := castle_info hc hm
  have hn : pc.kind ≠ .pawn := by simp [hk]
  have hp' := no_promotion hp hn
  have hmoved : movedPiece pc m = ⟨pc.color, .king⟩ := by
    simp [movedPiece, hp', ← hk]
  have layout : ∀ (c : Color) (s : CastleSide),
      rookHome c s ≠ castleRookDestination c s ∧
      rookHome c s ≠ castleKingDestination c s ∧ rookHome c s ≠ kingHome c ∧
      castleRookDestination c s ≠ castleKingDestination c s ∧
      castleRookDestination c s ≠ kingHome c := by
    intro c s
    cases c <;> cases s <;> decide
  obtain ⟨hne, h1, h2, h3, h4⟩ := layout pc.color side
  constructor
  · rw [← Nat.add_zero (material (applyBoard p m))]
    refine compare_pair p.board (applyBoard p m) _ _ 0 hne ?_ ?_
    · rw [← dst] at h1 h3
      rw [← src] at h2 h4
      simp [applyBoard, hs, hc, hr, h1, h2, h3, h4, hne, weight]
    · intro s hx hy
      simp only [applyBoard, hs, hmoved, hc, ite_eq_right hx, ite_eq_right hy]
      split_ifs <;> simp [weight]
  · have hcap : ¬IsCapture p m := by simp [IsCapture, hem, hs, IsEnPassant, hn]
    simp [applyPly, hs, hn, hcap]

/-- A reset strictly decreases the material budget. Otherwise the clock advances. -/
theorem step {p : Position} {m : Ply} (hl : IsLegalPly p m) :
    (material (applyPly p m).board < material p.board ∧ (applyPly p m).halfmoveClock = 0) ∨
    (material (applyPly p m).board ≤ material p.board ∧
      (applyPly p m).halfmoveClock = p.halfmoveClock + 1) := by
  obtain ⟨⟨pc, hs, _, hne, hd, hp, hm⟩, _⟩ := hl
  change (material (applyBoard p m) < _ ∧ _) ∨ (material (applyBoard p m) ≤ _ ∧ _)
  cases hc : castleSide? pc m with
  | some side => exact .inr (castle_material hs hc hm hp)
  | none =>
    have hsrc : applyBoard p m m.src = none := by simp [applyBoard, hs, hne]
    have hdst : applyBoard p m m.dst = some (movedPiece pc m) := by simp [applyBoard, hs]
    have rest : ∀ s, s ≠ m.src → s ≠ m.dst →
        weight s (applyBoard p m s) ≤ weight s (p.board s) := by
      intro s h₁ h₂
      simp only [applyBoard, hs, hc, ite_eq_right h₁, ite_eq_right h₂]
      split <;> simp [weight]
    by_cases pawn : pc.kind = .pawn
    · left
      refine ⟨compare_pair _ _ _ _ 1 hne ?_ rest, ?_⟩
      · obtain ⟨c, k⟩ := pc
        change k = .pawn at pawn
        subst k
        rw [hsrc, hdst, hs]
        rw [weight, zero_add]
        exact Nat.le_trans (pawn_weight hm hp) (Nat.le_add_right _ _)
      · simp [applyPly, hs, pawn]
    · have hp' := no_promotion hp pawn
      have he : weight m.dst (some (movedPiece pc m)) = weight m.src (some pc) := by
        simpa [movedPiece, hp'] using weight_nonpawn pc pawn m.dst m.src
      by_cases cap : p.board m.dst ≠ none
      · left
        refine ⟨compare_pair _ _ _ _ 1 hne ?_ rest, ?_⟩
        · rw [hsrc, hdst, hs, he, weight, zero_add]
          exact Nat.add_le_add_left (weight_capture p m hd cap) _
        · simp [applyPly, IsCapture, cap]
      · right
        constructor
        · rw [← Nat.add_zero (material (applyBoard p m))]
          refine compare_pair p.board (applyBoard p m) _ _ 0 hne ?_ rest
          rw [hsrc, hdst, hs, he, weight, zero_add, add_zero]
          exact Nat.le_add_right _ _
        · simp [applyPly, IsCapture, cap, hs, IsEnPassant, pawn]

/-- Available plies at clock limit `limit`. A legal step from below the limit
strictly decreases this rank, including when the clock is reset. -/
def budget (limit : ℕ) (p : Position) : ℕ :=
  limit * (material p.board + 1) - p.halfmoveClock

theorem budget_lt {p : Position} {m : Ply} {limit : ℕ} (h : p.halfmoveClock < limit)
    (hl : IsLegalPly p m) : budget limit (applyPly p m) < budget limit p := by
  unfold budget
  rw [Nat.mul_succ, Nat.mul_succ]
  rcases step hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have aux := Nat.mul_le_mul_left limit h₁
    rw [Nat.mul_succ] at aux
    omega
  · have aux := Nat.mul_le_mul_left limit h₁
    omega

theorem initial_material : material initialBoard = 126 := by
  let e : Square ≃ Fin 8 × Fin 8 :=
    ⟨fun s ↦ (s.file, s.rank), fun t ↦ ⟨t.1,t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold material
  rw [Fintype.sum_equiv e (fun s ↦ weight s (initialBoard s))
    (fun t ↦ weight ⟨t.1,t.2⟩ (initialBoard ⟨t.1,t.2⟩))
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

theorem initial_budget (limit : ℕ) : budget limit initialPosition = limit * 127 := by
  change limit * (material initialBoard + 1) - 0 = _
  rw [initial_material, Nat.sub_zero]

end Progress
end Chess
