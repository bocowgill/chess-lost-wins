module

public import ChessPerfectPlay.Chess5154.Mask

@[expose] public section

/-!
# What an opposing move can change in a partial board

A mask prescribing only friendly pieces and vacancies survives an opposing move away
from its destination, provided the two special captures have been accounted for.
-/

namespace Chess.Cover

open Exec Shelter

variable {t : Mask} {b : Board} {c : Color} {p : Position} {m : Ply}
  {pc : Piece} {s y : Square}

theorem apart (c : Color) : c.other ≠ c := by cases c <;> decide

theorem moved_color (pc : Piece) (m : Ply) : (movedPiece pc m).color = pc.color := by
  unfold movedPiece
  cases m.promotion <;> rfl

theorem landed (h : IsPseudoLegal p m) :
    ∃ u, applyBoard p m m.dst = some u ∧ u.color = p.turn := by
  obtain ⟨a, ha, hc, _⟩ := h
  exact ⟨movedPiece a m, by simp [applyBoard, ha], (moved_color a m).trans hc⟩

theorem outside {k : PieceKind} (hm : IsPseudoLegal p m) (hs : s ≠ m.dst)
    (hk : k ≠ .rook) (he : applyBoard p m s = some ⟨c,k⟩) : p.board s = some ⟨c,k⟩ := by
  obtain ⟨a, ha, _⟩ := hm
  cases r : castleSide? a m <;>
    simp only [applyBoard, ha, ite_eq_right hs, r] at he <;>
    split_ifs at he <;> first | exact he |
      (simp only [Option.some.injEq, Piece.mk.injEq] at he; exact (hk he.2.symm).elim)

theorem Home.after (h : Home c p.board) (hm : IsPseudoLegal p m)
    (turn : p.turn ≠ c) : Home c (applyBoard p m) := by
  intro s hs
  by_cases he : s = m.dst
  · obtain ⟨a, ha, ht⟩ := landed hm
    rw [he, ha] at hs
    cases hs
    exact (turn ht.symm).elim
  exact h _ (outside hm he (by decide) hs)

theorem Clear.away (h : Clear c p.board) (hm : IsPseudoLegal p m)
    (z : m.dst ∉ jumps c) : Clear c (applyBoard p m) := by
  intro s hs he
  exact h s hs (outside hm (by rintro rfl; exact z hs) (by decide) he)

structure Domestic (t : Mask) (c : Color) : Prop where
  ours : ∀ s v, t s = some (some v) → v.color = c
  castle : ∀ side, t (rookHome c.other side) = none ∧
    t (castleRookDestination c.other side) = none

def FitsOff (t : Mask) (b : Board) (y : Square) : Prop :=
  ∀ s, s ≠ y → ∀ v, t s = some v → b s = v

theorem Fits.after (h : Fits t p.board) (locality : Domestic t c)
    (turn : p.turn ≠ c) (ep : p.enPassantTarget = none) (hm : IsPseudoLegal p m) :
    FitsOff t (applyBoard p m) m.dst := by
  obtain ⟨a, ha, ht, _⟩ := hm
  intro x hx v hv
  have hb := h x v hv
  have src : x ≠ m.src := by
    intro he
    rw [he, ha] at hb
    subst v
    exact turn (ht.symm.trans (locality.ours _ _ hv))
  cases hr : castleSide? a m with
  | none => simp [applyBoard, ha, hx, src, hr, IsEnPassant, ep, hb]
  | some side =>
    have he : a.color = c.other := ht.trans (Color.other_of_ne (Ne.symm turn)).symm
    obtain ⟨hh, hd⟩ := locality.castle side
    have e₁ : x ≠ rookHome c.other side := by intro e; rw [e, hh] at hv; contradiction
    have e₂ : x ≠ castleRookDestination c.other side := by intro e; rw [e, hd] at hv; contradiction
    simp [applyBoard, ha, hx, src, hr, he, e₁, e₂, hb]

theorem FitsOff.full (h : FitsOff t b y) (hy : t y = none) : Fits t b := by
  intro x v hv
  exact h x (by rintro rfl; rw [hy] at hv; contradiction) v hv

/-- Only squares proved empty can be used as intermediate squares. -/
def dense (t : Mask) : Board := fun s ↦ (t s).getD (some ⟨.white, .pawn⟩)

theorem clear_dense (fit : FitsOff t b y) {x : Square} (h : PathClear (dense t) x y) :
    PathClear b x y := by
  intro s hs
  have ne : s ≠ y := by
    rintro rfl
    unfold OnOpenSegment StrictlyBetween at hs
    rcases hs with h | h | h <;> omega
  apply fit s ne
  have hd := h s hs
  cases ht : t s <;> simp [dense, ht] at hd ⊢
  exact hd

theorem attack_dense (fit : FitsOff t b y) {x : Square}
    (h : PieceAttacks (dense t) pc x y) : PieceAttacks b pc x y := by
  cases he : pc.kind <;> simp only [PieceAttacks, he] at h ⊢ <;> first | exact h |
    exact ⟨h.1, h.2.1, clear_dense fit h.2.2⟩

end Chess.Cover
