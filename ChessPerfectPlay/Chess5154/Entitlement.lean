module

public import ChessPerfectPlay.Chess5154.Shadow

@[expose] public section

/-!
# Copying from a player with fewer castling rights

Two games can have different castling rights. Following the same
move on the same pieces preserves inclusion of the rights of
each player, in whichever direction holds for that player.
For en passant we only need agreement when the selected move
actually uses it.
-/

namespace Chess.Comparison

open Mirror

def Sub (c : Color) (r s : CastlingRights) :=
  ∀ side, r.has c side → s.has c side

variable {r s : CastlingRights} {c : Color} {p q : Position} {m : Ply}

theorem Sub.refl (c : Color) (r : CastlingRights) : Sub c r r := fun _ t ↦ t

theorem Sub.rev (a : Sub c r s) : Sub c.other (rights r) (rights s) := by
  intro k
  simp only [has]
  exact a k

theorem Sub.both (a : Sub c r s) (d : Color) :
    Sub c (r.removeBoth d) (s.removeBoth d) := by
  intro k
  specialize a k
  cases c <;> cases d <;> cases k <;> first | exact a | simp [CastlingRights.removeBoth,
    CastlingRights.removeKingside,CastlingRights.removeQueenside,CastlingRights.has]

theorem Sub.rook (a : Sub c r s) (d : Color) (x : Square) :
    Sub c (removeRookRightAt r d x) (removeRookRightAt s d x) := by
  intro k
  specialize a k
  unfold removeRookRightAt
  split_ifs <;> cases c <;> cases d <;> cases k <;> first | exact a | exact id

theorem Sub.next (a : Sub c p.castlingRights q.castlingRights)
    (b : p.board = q.board) (m : Ply) :
    Sub c (nextCastlingRights p m) (nextCastlingRights q m) := by
  simp only [nextCastlingRights,b]
  cases q.board m.src with
  | none => exact a
  | some v =>
    have change : Sub c
        (if v.kind = .king then p.castlingRights.removeBoth v.color else if v.kind = .rook then
          removeRookRightAt p.castlingRights v.color m.src else p.castlingRights)
        (if v.kind = .king then q.castlingRights.removeBoth v.color else if v.kind = .rook then
          removeRookRightAt q.castlingRights v.color m.src else q.castlingRights) := by
      split_ifs
      · exact a.both _
      · exact a.rook _ _
      exact a
    cases q.board m.dst with
    | none => exact change
    | some u =>
      dsimp only
      split
      · exact change.rook _ _
      exact change

def Uses (p : Position) (m : Ply) :=
  ∃ v, p.board m.src = some v ∧ IsEnPassant p v m

/-- We require passage only for the current ply. -/
def Allowed (p q : Position) (m : Ply) :=
  Uses p m → p.enPassantTarget = q.enPassantTarget

theorem Allowed.free (h : p.enPassantTarget = none) (q : Position) (m : Ply) :
    Allowed p q m := by
  rintro ⟨v,_,ep⟩
  have bad := ep.2.2.1
  rw [h] at bad
  cases bad

theorem Allowed.effects {v : Piece} (ok : Allowed p q m) (b : p.board = q.board)
    (src : p.board m.src = some v) (move : PieceMovement p v m) :
    IsEnPassant p v m ↔ IsEnPassant q v m := by
  constructor
  · intro ep
    simpa only [IsEnPassant,←b,←ok ⟨_,src,ep⟩] using ep
  intro ep
  have dist := ep.2.1.1
  have files : m.src.file ≠ m.dst.file := by
    intro e
    simp [fileDistance,e] at dist
  simp only [PieceMovement,ep.1,IsPawnAdvance,IsPawnDoubleAdvance,IsPawnCapture,b,files,
    ep.2.2.2.1,false_and,false_or,reduceCtorEq,exists_false,and_false] at move
  exact move

theorem Sub.castle {v : Piece} (a : Sub p.turn p.castlingRights q.castlingRights)
    (b : p.board = q.board) (t : p.turn = q.turn) (castle : IsCastling p v m) :
    IsCastling q v m := by
  obtain ⟨k,w,h,d,right,more⟩ := castle
  refine ⟨k,by rwa [←t],by rwa [←t],by rwa [←t],by rw [←t]; exact a k right,?_⟩
  rw [←b,←t]
  exact more

theorem copy (b : p.board = q.board) (t : p.turn = q.turn)
    (a : Sub p.turn p.castlingRights q.castlingRights)
    (h : IsLegalPly p m) (ok : Allowed p q m) :
    IsLegalPly q m ∧ applyBoard p m = applyBoard q m ∧
    nextEnPassantTarget p m = nextEnPassantTarget q m := by
  obtain ⟨v,src,turn,ne,dst,prom,move⟩ := h.1
  have other := (congrFun b m.src).symm.trans src
  have ep := ok.effects b src move
  have eq : applyBoard p m = applyBoard q m := by
    cases side : castleSide? v m <;> simp only [applyBoard,src,other,side,ep,b]
    funext z
    split_ifs <;> rfl
  have mid : PieceMovement q v m := by
    have castles : IsCastling p v m → IsCastling q v m := a.castle b t
    cases kind : v.kind <;> simp only [PieceMovement,kind,b,ep] at move ⊢
    all_goals first | exact move | exact Or.imp_right castles move
  refine ⟨⟨⟨v,other,turn.trans t,ne,?_,prom,mid⟩,?_⟩,eq,?_⟩
  · simpa only [DestinationAllowed,←b,←t] using dst
  · rw [←eq,←t]
    exact h.2
  simp only [nextEnPassantTarget,b,other]
  split_ifs <;> rfl

end Chess.Comparison
