module

public import ChessPerfectPlay.Chess5154.Marker

@[expose] public section

/-!
# Lifting a White reply across a one-step pawn difference

The actual reply with the advanced pawn is legal in the virtual
game. If the two-step push is still legal there, the difference is
again confined to the two marked squares before it is played.
-/

namespace Chess.Tempo

variable {f : BoardIndex} {p q : Position} {m : Ply} {k : PieceKind}

theorem midpoint (f : BoardIndex) :
    OnOpenSegment (push f).src (push f).dst (midSq f) :=
  .inl ⟨rfl,rfl,by change min 6 4 < 5 ∧ 5 < max 6 4; decide⟩

theorem validPush (ok : IsLegalPly p (push f)) :
    p.board (midSq f) = none ∧ p.board (endSq f) = none ∨
      p.board (backSq f) ≠ some blackPawn := by
  by_cases h : p.board (backSq f) = some blackPawn
  · left
    obtain ⟨v,on,_,_,_,_,shape⟩ := ok.1
    change p.board (backSq f) = _ at on
    cases Option.some.inj (on.symm.trans h)
    simp only [blackPawn,PieceMovement,IsPawnAdvance,IsPawnCapture,IsEnPassant,PawnAttacks] at shape
    rcases shape with ⟨_,_,r⟩|⟨_,d,clear,_⟩|⟨⟨a,_⟩,_⟩|⟨_,⟨a,_⟩,_⟩
    · change 4 + 1 = (6:ℕ) at r; contradiction
    · exact ⟨clear _ (midpoint f),d⟩
    · simp [push,fileDistance] at a
    · simp [push,fileDistance] at a
  exact .inr h

theorem Early.liftMove (h : Early f p q) (ok : IsLegalPly q m) :
    IsLegalPly p m ∧ (IsLegalPly (applyPly p m) (push f) →
      Marker f (applyPly p m) (applyPly q m)) := by
  obtain ⟨⟨c,k⟩,src,col,ne,dst,prom,move⟩ := ok.1
  change c = q.turn at col
  rw [h.white] at col
  subst c
  have turn := h.turn.trans h.white
  have low := (h.home.place _ _ src).low
  have agree := h.toMarker.low (s := m.src) (by omega)
  have source := agree.trans src
  obtain ⟨high,_,king⟩ := h.home.range h.white src move
  have no : m.promotion = none := by
    have short : m.dst.rank ≠ 7 := by intro e; rw [e] at high; contradiction
    simpa [ValidPromotion,short] using prom
  have castle := h.home.ordinary h.white src move
  have ep (u : Position) (bound : ∀ t, u.enPassantTarget = some t → t.rank.val = 5) :
      ¬IsEnPassant u ⟨.white,k⟩ m := by
    rintro ⟨_,⟨_,r⟩,e,_⟩
    have t := bound _ e
    change m.src.rank.val + 1 = m.dst.rank.val at r
    omega
  have pa := ordinary_board source no castle (ep p h.leftEP)
  have qa := ordinary_board src no castle (ep q h.rightEP)
  have sb : m.src ≠ backSq f := by intro e; rw [e] at low; contradiction
  have sm : m.src ≠ midSq f := by intro e; rw [e] at low; contradiction
  have db : m.dst ≠ backSq f := by intro e; rw [e] at high; contradiction
  constructor
  · refine ⟨⟨_,source,turn.symm,ne,h.toMarker.dest high dst,prom,h.move src move⟩,?_⟩
    rw [turn]
    rintro ⟨x,atKing,hit⟩
    have bound : x.rank.val ≤ 1 := by
      simp only [pa] at atKing
      split_ifs at atKing
      · rename_i eq
        have e := congrArg Piece.kind (Option.some.inj atKing)
        exact eq.symm ▸ king e
      · have atHome := h.home.place _ _ (h.toMarker.white atKing)
        simp only [near] at atHome
        omega
    exact (h.away.update low pa).clear bound hit
  intro long
  have back : (applyPly p m).board (backSq f) = some blackPawn := by
    change applyBoard _ _ _ = _
    simp [pa,Ne.symm db,Ne.symm sb,h.back]
  have gap := ((validPush long).resolve_right (not_not.mpr back)).1
  have dm : m.dst ≠ midSq f := by
    intro e
    change applyBoard p m (midSq f) = none at gap
    simp [pa,e] at gap
  refine ⟨back,gap,?_,?_,?_,congrArg Color.other h.turn,?_⟩
  · change applyBoard q m _ = _
    simp [qa,Ne.symm db,Ne.symm sb,h.empty]
  · change applyBoard q m _ = _
    simp [qa,Ne.symm dm,Ne.symm sm,h.advanced]
  · intro s hb hm
    change applyBoard p m s = applyBoard q m s
    simp [pa,qa,h.agree _ hb hm]
  · change nextCastlingRights p m = nextCastlingRights q m
    simp only [nextCastlingRights,agree,h.agree _ db dm,h.rights]

end Chess.Tempo
