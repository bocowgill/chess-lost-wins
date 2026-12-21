module

public import ChessPerfectPlay.Chess5154.Deadline

@[expose] public section

/-!
# A local geometric filter for checks

If a home king's five neighbors are all friendly and none of the four knight-check
squares holds an opposing knight, the king cannot be in check. With en passant excluded,
a legal enemy move giving check must land on one of these nine squares.
-/

namespace Chess.Shelter

open Exec

def wall : Color → List Square
  | .white => [⟨3,0⟩, ⟨5,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨5,1⟩]
  | .black => [⟨3,7⟩, ⟨5,7⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨5,6⟩]

def jumps : Color → List Square
  | .white => [⟨2,1⟩, ⟨6,1⟩, ⟨3,2⟩, ⟨5,2⟩]
  | .black => [⟨2,6⟩, ⟨6,6⟩, ⟨3,5⟩, ⟨5,5⟩]

def zone (c : Color) := wall c ++ jumps c

theorem nine (c : Color) : (zone c).length = 9 ∧ (zone c).Nodup := by
  cases c <;> decide

def ray (x y : Square) :=
  x ≠ y ∧ (x.file = y.file ∨ x.rank = y.rank ∨ fileDistance x y = rankDistance x y)

def near (x y : Square) :=
  x ≠ y ∧ fileDistance x y ≤ 1 ∧ rankDistance x y ≤ 1

def jump (x y : Square) :=
  fileDistance x y = 1 ∧ rankDistance x y = 2 ∨ fileDistance x y = 2 ∧ rankDistance x y = 1

instance (x y : Square) : Decidable (ray x y) := by unfold ray; infer_instance
instance (x y : Square) : Decidable (near x y) := by unfold near; infer_instance
instance (x y : Square) : Decidable (jump x y) := by unfold jump; infer_instance
instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment StrictlyBetween
  infer_instance

/-- Only fixed, piece-free geometry is enumerated. -/
def geometry (c : Color) (x : Square) : Bool :=
  let y := kingHome c
  (!decide (near x y) || decide (x ∈ wall c)) &&
  (!decide (jump x y) || decide (x ∈ jumps c)) &&
  (!decide (ray x y) || decide (x ∈ wall c) ||
    (wall c).any fun s ↦ decide (OnOpenSegment x y s))

private theorem geometry_all (c : Color) : (squares.all (geometry c)) = true := by
  cases c <;> decide +kernel

private theorem geometric (c : Color) (x : Square) :
    (near x (kingHome c) → x ∈ wall c) ∧
    (jump x (kingHome c) → x ∈ jumps c) ∧
    (ray x (kingHome c) → x ∈ wall c ∨
      ∃ s ∈ wall c, OnOpenSegment x (kingHome c) s) := by
  have hg := List.all_eq_true.mp (geometry_all c) x (mem_squares x)
  simp [geometry] at hg
  tauto

private theorem pawn_near {c : Color} {x y : Square} (h : PawnAttacks c x y) : near x y := by
  have hf := h.1
  have hn : x ≠ y := by
    intro he
    simp [fileDistance, he] at hf
  refine ⟨hn, hf.le, ?_⟩
  have hd := h.2
  unfold rankDistance Nat.dist
  cases c <;> simp only at hd <;> omega

/-- The condition is only used to rule out check. Existence of a king is not needed. -/
structure Intact (c : Color) (b : Board) : Prop where
  home : ∀ s, b s = some ⟨c, .king⟩ → s = kingHome c
  covered : ∀ s ∈ wall c, ∃ pc, b s = some pc ∧ pc.color = c
  clear : ∀ s ∈ jumps c, b s ≠ some ⟨c.other, .knight⟩

variable {c : Color} {b : Board} {p : Position} {m : Ply}

theorem Intact.safe (h : Intact c b) : ¬InCheck b c := by
  rintro ⟨y, hy, x, ⟨d, k⟩, hx, he, ha⟩
  rw [h.home y hy] at ha
  change d = c.other at he
  subst d
  obtain ⟨adj, knight, line⟩ := geometric c x
  have off : x ∉ wall c := by
    intro hw
    obtain ⟨pc, hp, eq⟩ := h.covered x hw
    rw [hx] at hp
    cases hp
    cases c <;> contradiction
  have blocked : ray x (kingHome c) → PathClear b x (kingHome c) → False := by
    intro hr hc
    obtain ⟨s, hs, hb⟩ := (line hr).resolve_left off
    obtain ⟨pc, hp, _⟩ := h.covered s hs
    rw [hc s hb] at hp
    contradiction
  cases k with
  | pawn => exact off (adj (pawn_near ha))
  | knight => exact h.clear x (knight ha) hx
  | king => exact off (adj ha)
  | bishop => exact blocked ⟨ha.1, .inr (.inr ha.2.1)⟩ ha.2.2
  | rook => exact blocked ⟨ha.1, ha.2.1.imp_right Or.inl⟩ ha.2.2
  | queen => exact blocked ⟨ha.1, ha.2.1⟩ ha.2.2

def intact (c : Color) (b : Board) : Bool :=
  (squares.all fun s ↦ decide (b s = some ⟨c, .king⟩ → s = kingHome c)) &&
    ((wall c).all fun s ↦ (b s).any fun pc ↦ decide (pc.color = c)) &&
    ((jumps c).all fun s ↦ decide (b s ≠ some ⟨c.other, .knight⟩))

theorem intact_iff (c : Color) (b : Board) : intact c b = true ↔ Intact c b := by
  simp [intact, Option.any_eq_true]
  exact ⟨fun h ↦ ⟨fun s ↦ (imp_iff_not_or).mpr (h.1.1 s), h.1.2, h.2⟩,
    fun h ↦ ⟨⟨fun s ↦ imp_iff_not_or.mp (h.home s), h.covered⟩, h.clear⟩⟩

private theorem castle_far (a : Color) (side : CastleSide) (s : Square)
    (hw : s ∈ wall a.other) :
    s ≠ rookHome a side ∧ s ≠ castleRookDestination a side := by
  cases a <;> cases side <;> simp [Color.other, wall] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prior {pc : Piece} {s : Square} {k : PieceKind}
    (hs : p.board m.src = some pc) (ht : pc.color = p.turn) (hk : k ≠ .rook)
    (after : applyBoard p m s = some ⟨p.turn.other, k⟩) :
    p.board s = some ⟨p.turn.other, k⟩ := by
  by_cases h : s = m.dst
  · have e : (movedPiece pc m).color = p.turn := by
      unfold movedPiece
      cases m.promotion <;> exact ht
    simp only [applyBoard, hs, ite_eq_left h, Option.some.injEq] at after
    rw [after] at e
    change p.turn.other = p.turn at e
    cases he : p.turn <;> rw [he] at e <;> contradiction
  · cases eq : castleSide? pc m <;>
      simp only [applyBoard, hs, ite_eq_right h, eq] at after <;>
      split_ifs at after <;> first | exact after |
        (simp only [Option.some.injEq, Piece.mk.injEq] at after; exact (hk after.2.symm).elim)

theorem Intact.after (h : Intact p.turn.other p.board) (ep : p.enPassantTarget = none)
    (hl : IsPseudoLegal p m) (out : m.dst ∉ zone p.turn.other) :
    Intact p.turn.other (applyBoard p m) := by
  obtain ⟨pc, hs, ht, _⟩ := hl
  simp only [zone, List.mem_append, not_or] at out
  constructor
  · intro s he
    exact h.home s (prior hs ht (by decide) he)
  · intro s hw
    obtain ⟨v, hv, hc⟩ := h.covered s hw
    have hdst : s ≠ m.dst := by rintro rfl; exact out.1 hw
    have hsrc : s ≠ m.src := by
      intro he
      rw [he, hs] at hv
      cases hv
      rw [ht] at hc
      cases hturn : p.turn <;> rw [hturn] at hc <;> contradiction
    refine ⟨v, ?_, hc⟩
    cases eq : castleSide? pc m with
    | none => simp [applyBoard, hs, hdst, hsrc, eq, IsEnPassant, ep, hv]
    | some side =>
      obtain ⟨rh, rd⟩ := castle_far p.turn side s hw
      simp [applyBoard, hs, hdst, hsrc, eq, ht, rh, rd, hv]
  · intro s hj he
    have hd : s ≠ m.dst := by rintro rfl; exact out.2 hj
    apply h.clear s hj
    cases eq : castleSide? pc m <;>
      simp only [applyBoard, hs, ite_eq_right hd, eq] at he <;>
      split_ifs at he <;> first | exact he | simp at he

theorem check_zone (h : Intact p.turn.other p.board) (ep : p.enPassantTarget = none)
    (hl : IsLegalPly p m) (hc : InCheck (applyPly p m).board (applyPly p m).turn) :
    m.dst ∈ zone p.turn.other := by
  by_contra out
  exact (h.after ep hl.1 out).safe hc

/-- Try a recapture rather than generating an entire reply list. Success alone is used. -/
def recapture (q : Position) (y : Square) : Bool :=
  (kingHome q.turn :: wall q.turn ++ squares).any fun x ↦ legal q ⟨x, y, none⟩

theorem recapture_sound {q : Position} {y : Square} (h : recapture q y) : HasLegalPly q := by
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  exact ⟨_, (legal_iff _ _).mp hx⟩

/-- A conservative test. An illegal move, no check, or one verified recapture suffices. -/
def harmless (p : Position) (m : Ply) : Bool :=
  !pseudo p m || !inCheck (afterBoard p m) p.turn.other || recapture (play p m) m.dst

theorem harmless_sound (hl : IsLegalPly p m) (h : harmless p m) :
    ¬IsCheckmate (applyPly p m) := by
  intro mate
  have he : inCheck (afterBoard p m) p.turn.other = true := by
    rw [afterBoard_eq, inCheck_iff]
    exact mate.1
  have hp := (pseudo_iff p m).mpr hl.1
  simp only [harmless, hp, he, Bool.not_true, Bool.false_or, play_eq] at h
  exact mate.2 (recapture_sound h)

def testPiece (p : Position) (x : Square) : Bool :=
  match p.board x with
  | none => true
  | some pc =>
    if pc.color = p.turn then
      (zone p.turn.other).all fun y ↦
        (requests pc y).all fun z ↦ harmless p ⟨x, y, z⟩
    else true

def last (p : Position) : Bool :=
  p.enPassantTarget.isNone && intact p.turn.other p.board && squares.all (testPiece p)

theorem last_sound (h : last p) (hl : IsLegalPly p m) : ¬IsCheckmate (applyPly p m) := by
  intro mate
  simp only [last, Bool.and_eq_true, Option.isNone_iff_eq_none, intact_iff, List.all_eq_true] at h
  have dst := check_zone h.1.2 h.1.1 hl mate.1
  have src := h.2 m.src (mem_squares _)
  obtain ⟨pc, hs, ht, _, _, hp, _⟩ := hl.1
  simp only [testPiece, hs, ht, ite_true, List.all_eq_true] at src
  exact harmless_sound hl (src m.dst dst m.promotion (request_mem hp)) mate

theorem last_avoids (h : last p) : ¬Within p.turn 1 p := by
  intro tree
  obtain ⟨_, m, hl, win⟩ := (Within.attack_iff rfl).mp tree
  exact last_sound h hl (Within.zero_iff.mp win).2

end Chess.Shelter
