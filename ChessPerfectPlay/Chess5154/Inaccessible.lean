module

public import ChessPerfectPlay.Chess5154.Roster

@[expose] public section

/-!
# Excluding an approach to a marked square

In the full guard formation some men are untouchable even though they
are not defended. Test all *unobserved* sources geometrically. Sliders
need a clear line. All possible knight origins must be observed.
-/

namespace Chess.Cover

open Exec

instance (x y : Square) : Decidable (aligned x y) := by unfold aligned; infer_instance
instance (x y : Square) : Decidable (adjacent x y) := by unfold adjacent; infer_instance
instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment StrictlyBetween
  infer_instance

def leaper (x y : Square) : Prop :=
  fileDistance x y = 1 ∧ rankDistance x y = 2 ∨
  fileDistance x y = 2 ∧ rankDistance x y = 1

instance (x y : Square) : Decidable (leaper x y) := by unfold leaper; infer_instance

def blocked (t : Mask) (y : Square) : Bool :=
  squares.all fun x ↦ (t x).isSome ||
    (decide (¬adjacent x y ∧ ¬leaper x y) &&
      (!decide (aligned x y) ||
        squares.any fun s ↦ (t s).join.isSome && decide (OnOpenSegment x y s)))

variable {p : Position} {d : Color} {t : Mask} {m : Ply}

theorem Fits.origin (fit : Fits t p.board) (ours : Domestic t d)
    (turn : p.turn ≠ d) (hl : IsPseudoLegal p m) : t m.src = none := by
  obtain ⟨pc,hs,hc,_⟩ := hl
  cases k : t m.src with
  | none => rfl
  | some v =>
    have he := (fit _ _ k).symm.trans hs
    rw [he] at k
    exact (turn (hc.symm.trans (ours.ours _ _ k))).elim

theorem blocked_impossible (fit : Fits t p.board) (ours : Domestic t d)
    (turn : p.turn ≠ d) (hl : IsPseudoLegal p m) (full : p.board m.dst ≠ none)
    (test : blocked t m.dst = true) : False := by
  have hx := List.all_eq_true.mp test m.src (mem_squares _)
  rw [fit.origin ours turn hl] at hx
  simp only [Option.isSome_none,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,List.any_eq_true] at hx
  have line : aligned m.src m.dst → PathClear p.board m.src m.dst → False := by
    intro along clear
    obtain ⟨s,_,known,member⟩ := hx.2.resolve_left (not_not.mpr along)
    cases he : t s with
    | none => simp [he] at known
    | some v =>
      have eq := (fit _ _ he).symm.trans (clear _ member)
      simp [he,eq] at known
  obtain ⟨⟨c,k⟩,_,hc,ne,_,_,hm⟩ := hl
  change c = p.turn at hc
  cases k <;> simp only [PieceMovement] at hm
  · rcases hm with h | ⟨side,e,src,dst,_,_,clear,_⟩
    · exact hx.1.1 ⟨ne,h⟩
    apply full
    apply clear
    rw [src,dst]
    cases p.turn <;> cases side <;> decide
  · exact line ⟨ne,hm.1⟩ hm.2
  · exact line ⟨ne,hm.1.imp_right Or.inl⟩ hm.2
  · exact line ⟨ne,.inr (.inr hm.1)⟩ hm.2
  · exact hx.1.2 hm
  · rcases hm with h | h | ⟨⟨file,rank⟩,_⟩ | h
    · exact full h.2.1
    · exact full h.2.1
    · apply hx.1.1
      refine ⟨ne,file.le,?_⟩
      unfold rankDistance Nat.dist
      cases c <;> simp only at rank <;> omega
    exact full h.2.2.2.1

/-- A front rank which cannot contain an opposing pawn excludes promotion. -/
def noEntry (t : Mask) (d : Color) : Bool :=
  squares.all fun s ↦ decide ((d = .black ∧ s.rank = 6 ∨ d = .white ∧ s.rank = 1) →
    (t s).isSome = true)

theorem noEntry_clear (fit : Fits t p.board) (ours : Domestic t d)
    (turn : p.turn = d.other) (hl : IsPseudoLegal p m)
    (test : noEntry t d = true) : m.promotion = none := by
  have small := of_decide_eq_true (List.all_eq_true.mp test m.src (mem_squares _))
  have free := fit.origin ours (turn.trans_ne (apart d)) hl
  rw [free] at small
  simp only [Option.isSome_none,Bool.false_eq_true,imp_false] at small
  obtain ⟨⟨c,k⟩,_,hc,_,_,pr,hm⟩ := hl
  by_cases pawn : k = .pawn
  · subst k
    change c = p.turn at hc
    have eq := hc.trans turn
    rw [eq] at hm pr
    cases d <;>
      simp only [PieceMovement,Color.other,IsPawnAdvance,IsPawnDoubleAdvance,
        IsPawnCapture,IsEnPassant,PawnAttacks] at hm <;>
      simp only [ValidPromotion,Color.other,true_and] at pr <;>
      split_ifs at pr <;> first | exact pr |
        (exfalso
         rename_i dest
         simp at small
         apply small
         apply Fin.ext
         simp only [Fin.ext_iff] at dest
         rcases hm with ⟨_,_,h⟩ | ⟨_,_,_,hs,hd⟩ | ⟨⟨_,h⟩,_⟩ | ⟨_,⟨_,h⟩,_⟩ <;>
           first | omega | (simp only [Fin.ext_iff] at hd; omega))
  exact Progress.no_promotion pr pawn

end Chess.Cover
