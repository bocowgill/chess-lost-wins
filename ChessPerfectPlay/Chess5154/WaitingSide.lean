module

public import ChessPerfectPlay.Chess5154.MissingKey

@[expose] public section

/-!
# A reversible move fixes the waiting player's entire army and rights

In this file "quiet" means no capture and no pawn move. In particular,
castling and other moves that lose a right are allowed.
-/

namespace Chess.History

structure SideEq (d : Color) (p q : Position) : Prop where
  men : ∀ s k, p.board s = some ⟨d,k⟩ ↔ q.board s = some ⟨d,k⟩
  rights : ∀ side, p.castlingRights.has d side = q.castlingRights.has d side

variable {p q r : Position} {m : Ply} {d : Color}

theorem SideEq.symm (h : SideEq d p q) : SideEq d q p :=
  ⟨fun s k ↦ (h.men s k).symm,fun side ↦ (h.rights side).symm⟩

theorem SideEq.trans (h : SideEq d p q) (k : SideEq d q r) : SideEq d p r :=
  ⟨fun s t ↦ (h.men s t).trans (k.men s t),fun side ↦ (h.rights side).trans (k.rights side)⟩

theorem side_eq (d : Color) (h : SamePosition p q) : SideEq d p q :=
  ⟨fun s k ↦ by rw [h.board],fun side ↦ by rw [h.2.2.1]⟩

theorem together (a : SideEq d p q) (b : SideEq d.other p q)
    (turn : p.turn = q.turn) (ep : p.enPassantTarget = q.enPassantTarget) :
    SamePosition p q := by
  have all (e : Color) : SideEq e p q := by
    by_cases h : d = e
    · exact h ▸ a
    rw [← Color.other_of_ne h]
    exact b
  refine SamePosition.of_fields ?_ turn ?_ ep
  · funext s
    cases hp : p.board s with
    | none =>
      cases hq : q.board s with
      | none => rfl
      | some pc =>
        have := ((all pc.color).men s pc.kind).mpr hq
        rw [hp] at this
        cases this
    | some pc => exact (((all pc.color).men s pc.kind).mp hp).symm
  have ext (u v : CastlingRights) (h : ∀ c t, u.has c t = v.has c t) : u = v := by
    have ww := h .white .kingside
    have wq := h .white .queenside
    have bb := h .black .kingside
    have bq := h .black .queenside
    cases u; cases v
    simp only [CastlingRights.has] at *
    congr
  exact ext _ _ fun e ↦ (all e).rights

theorem rook_target_empty {v : Piece} {side : CastleSide}
    (hc : castleSide? v m = some side) (move : PieceMovement p v m) :
    p.board (castleRookDestination v.color side) = none := by
  obtain ⟨king,src,dst,_⟩ := Progress.castle_info hc move
  simp only [PieceMovement,king] at move
  rcases move with h | ⟨s,e,_,t,_,_,clear,_⟩
  · rw [src,dst] at h
    have bad : ∀ a s, ¬ fileDistance (kingHome a) (castleKingDestination a s) ≤ 1 := by
      intro a s
      cases a <;> cases s <;> decide
    exact (bad _ _ h.1).elim
  have col : v.color = p.turn := congrArg Piece.color e
  have ident : side = s := by
    rw [←col,dst] at t
    have inj : ∀ a, Function.Injective (castleKingDestination a) := by
      intro a i j
      cases a <;> cases i <;> cases j <;> decide
    exact inj _ t
  subst s
  apply clear
  rw [src,←col]
  cases v.color <;> cases side <;> decide

theorem waiting (leg : IsLegalPly p m) (quiet : ¬Resets p m) (other : p.turn ≠ d) :
    SideEq d p (applyPly p m) ∧ (applyPly p m).enPassantTarget = none := by
  obtain ⟨v,src,col,_,_,_,move⟩ := leg.1
  have empty : p.board m.dst = none := by
    by_contra no
    exact quiet (.inr (.inl no))
  have nonpawn : v.kind ≠ .pawn := fun pawn ↦ quiet (.inl ⟨v,src,pawn⟩)
  have off : v.color ≠ d := col.trans_ne other
  have ep : ¬IsEnPassant p v m := fun h ↦ quiet (.inr (.inr ⟨v,src,h⟩))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s k
    change _ ↔ applyBoard p m s = _
    by_cases dst : s = m.dst
    · have ne : movedPiece v m ≠ ⟨d,k⟩ :=
        fun h ↦ off ((Cover.moved_color v m).symm.trans (congrArg Piece.color h))
      simp [applyBoard,src,dst,empty,ne]
    by_cases start : s = m.src
    · subst s
      have ne : v ≠ ⟨d,k⟩ := fun h ↦ off (congrArg Piece.color h)
      simp [applyBoard,src,dst,ne]
    cases hc : castleSide? v m with
    | none => simp [applyBoard,src,dst,start,hc,ep]
    | some side =>
      by_cases tgt : s = castleRookDestination v.color side
      · have free := rook_target_empty hc move
        simp only [applyBoard,src,ite_eq_right dst,ite_eq_right start,hc,ite_eq_left tgt]
        rw [tgt,free]
        simp [off]
      by_cases home : s = rookHome v.color side
      · have rook := (Progress.castle_info hc move).2.2.2.1
        simp only [applyBoard,src,ite_eq_right dst,ite_eq_right start,hc,ite_eq_right tgt,ite_eq_left home]
        rw [home,rook]
        simp [off]
      simp [applyBoard,src,dst,start,hc,tgt,home]
  · intro side
    change _ = (nextCastlingRights p m).has d side
    simp only [nextCastlingRights,src,empty]
    unfold removeRookRightAt
    generalize v.color = c at off ⊢
    split_ifs <;> cases c <;> cases d <;> cases side <;> first | rfl | exact (off rfl).elim
  · simp [applyPly,nextEnPassantTarget,src,nonpawn]

end Chess.History
