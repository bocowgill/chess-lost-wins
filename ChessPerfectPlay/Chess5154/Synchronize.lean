module

public import ChessPerfectPlay.Chess5154.LiftMove

@[expose] public section

/-!
# Closing the one-step gap

Whenever the virtual two-square push is legal, the corresponding
one-square completion is legal too. Afterwards, the attacker in the
virtual game may have an additional capture. The directions matter.
-/

namespace Chess.Tempo

variable {f : BoardIndex} {p q : Position}

theorem Marker.align (h : Marker f p q) (move : IsLegalPly p (push f)) :
    IsLegalPly q (second f) ∧ ExtraOption (applyPly q (second f)) (applyPly p (push f)) := by
  have src : p.board (push f).src = some blackPawn := h.back
  have aux : q.board (second f).src = some blackPawn := h.advanced
  have turn : p.turn = .black := by
    obtain ⟨pc,on,col,_⟩ := move.1
    cases (Option.some.inj (on.symm.trans src))
    exact col.symm
  have turn' := h.turn.symm.trans turn
  have vacant := ((validPush move).resolve_right (not_not.mpr h.back)).2
  have dest : p.board (push f).dst = none := vacant
  have dest' : q.board (second f).dst = none :=
    (h.low (s := endSq f) (by simp [endSq])).symm.trans vacant
  have pa := ordinary_board (a := push f) src rfl (by simp [blackPawn,castleSide?])
    (by simp [IsEnPassant,blackPawn,PawnAttacks,push,fileDistance])
  have qa := ordinary_board (a := second f) aux rfl (by simp [blackPawn,castleSide?])
    (by simp [IsEnPassant,blackPawn,PawnAttacks,second,midSq,endSq,fileDistance])
  have eq : applyBoard q (second f) = applyBoard p (push f) := by
    funext x
    have mid : backSq f ≠ midSq f := by simp [backSq,midSq]
    have finish : (push f).dst = endSq f := rfl
    have start : (push f).src = backSq f := rfl
    rw [qa,pa]
    have ss : (second f).src = midSq f := rfl
    have ee : (second f).dst = endSq f := rfl
    simp only [finish,start,ss,ee]
    by_cases he : x = endSq f
    · simp [he]
    by_cases hb : x = backSq f
    · simp only [ite_eq_right he,ite_eq_left hb]
      rw [hb]
      simp only [ite_eq_right mid,h.empty]
    by_cases hm : x = midSq f
    · simp only [ite_eq_right he,ite_eq_right hb,ite_eq_left hm]
      rw [hm,h.gap]
    simp only [ite_eq_right he,ite_eq_right hb,ite_eq_right hm,h.agree _ hb hm]
  constructor
  · refine ⟨⟨_,aux,turn'.symm,?_,?_,?_,?_⟩,?_⟩
    · simp [second,midSq,endSq]
    · simp [DestinationAllowed,dest']
    · simp [ValidPromotion,blackPawn,second,endSq]
    · exact Or.inl ⟨rfl,dest',rfl⟩
    rw [eq,←h.turn]
    exact move.2
  refine ⟨eq,congrArg Color.other h.turn.symm,?_,?_,?_⟩
  · change nextCastlingRights _ _ = nextCastlingRights _ _
    simp [nextCastlingRights,src,aux,dest,dest',blackPawn,h.rights]
  · rw [clock_zero (Or.inl ⟨_,aux,rfl⟩),clock_zero (Or.inl ⟨_,src,rfl⟩)]
  · change nextEnPassantTarget q (second f) = none
    simp only [nextEnPassantTarget,aux]
    simp [IsPawnDoubleAdvance,blackPawn,second,midSq]

theorem Early.align (h : Early f p q) {m : Ply} (move : IsLegalPly q m)
    (long : IsLegalPly (applyPly p m) (push f)) :
    IsLegalPly (applyPly q m) (second f) ∧
    ExtraOption (applyPly (applyPly q m) (second f)) (applyPly (applyPly p m) (push f)) :=
  ((h.liftMove move).2 long).align long

/-- The virtual player commits to a double step against every opponent move. -/
def HoldsNext (f : BoardIndex) (p : Position) : Prop :=
  ∀ m, IsLegalPly p m →
    IsLegalPly (applyPly p m) (push f) ∧ ¬Threat .white (applyPly (applyPly p m) (push f))

theorem HoldsNext.safe (turn : p.turn = .white) (h : HoldsNext f p) :
    ¬Threat .white p := by
  intro attack
  cases attack with
  | mate | defend => contradiction
  | attack _ _ move tree =>
    obtain ⟨defense,no⟩ := h _ move
    cases tree with
    | attack ht => simp [applyPly,turn,Color.other] at ht
    | mate _ hm => exact hm.2 ⟨_,defense⟩
    | defend _ _ _ _ all => exact no (all _ defense)

theorem Early.carry (h : Early f p q) (ok : HoldsNext f p) : ¬Threat .white q := by
  intro attack
  have turn := h.white
  cases attack with
  | mate | defend => contradiction
  | attack _ _ move tree =>
    obtain ⟨long,no⟩ := ok _ (h.liftMove move).1
    obtain ⟨short,better⟩ := h.align move long
    cases tree with
    | attack ht => simp [applyPly,turn,Color.other] at ht
    | mate _ hm => exact hm.2 ⟨_,short⟩
    | defend _ _ _ _ all =>
      exact no (better.attack ((Color.other_other _).trans turn) (all _ short))

end Chess.Tempo
