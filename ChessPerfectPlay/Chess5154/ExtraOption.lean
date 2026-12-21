module

public import ChessPerfectPlay.Chess5154.Uniform

@[expose] public section

/-!
# Extra en-passant options for an attacker

If it is the attacker's turn, removing the en-passant option cannot
create a forced win. This comparison needs only a one-step simulation.
It does not assert equality of legal move lists or repetition keys.
-/

namespace Chess

structure ExtraOption (p q : Position) : Prop where
  board : p.board = q.board
  turn : p.turn = q.turn
  rights : p.castlingRights = q.castlingRights
  clock : p.halfmoveClock = q.halfmoveClock
  empty : p.enPassantTarget = none

namespace ExtraOption

variable {p q : Position} {m : Ply} {pc : Piece} {c : Color}

theorem impossible (h : ExtraOption p q) (hm : PieceMovement p pc m) :
    ¬IsEnPassant q pc m := by
  intro he
  have hd := he.2.1.1
  have hn : m.src.file ≠ m.dst.file := by
    intro eq
    simp [fileDistance, eq] at hd
  have hem := he.2.2.2.1
  simp only [PieceMovement,he.1,IsPawnAdvance,IsPawnDoubleAdvance,
    IsPawnCapture,h.board,hn,hem,false_and,false_or,reduceCtorEq,exists_false,and_false] at hm
  simp [IsEnPassant,h.empty] at hm

theorem simulate (h : ExtraOption p q) (hl : IsLegalPly p m) :
    IsLegalPly q m ∧ applyPly p m = applyPly q m := by
  obtain ⟨pc,hs,ht,hn,hd,hp,hm⟩ := hl.1
  have he : ¬IsEnPassant p pc m := by simp [IsEnPassant,h.empty]
  have he' := h.impossible hm
  have hq := (congrFun h.board m.src).symm.trans hs
  have ab : applyBoard p m = applyBoard q m := by
    cases hc : castleSide? pc m <;> simp [applyBoard,hs,hq,h.board,hc,he,he']
  constructor
  · refine ⟨⟨pc,hq,ht.trans h.turn,hn,?_,hp,?_⟩,?_⟩
    · simpa only [DestinationAllowed,←h.board,←h.turn] using hd
    · simpa only [PieceMovement,IsCastling,h.board,h.turn,h.rights,he,he'] using hm
    · rw [←ab,←h.turn]
      exact hl.2
  have cap : IsCapture p m ↔ IsCapture q m := by
    simp [IsCapture,hs,hq,he,he',h.board]
  have target : nextEnPassantTarget p m = nextEnPassantTarget q m := by
    simp only [nextEnPassantTarget,hs,hq,h.board]
    split_ifs <;> rfl
  have cr : nextCastlingRights p m = nextCastlingRights q m := by
    simp only [nextCastlingRights,h.board,h.rights]
  have clk : (applyPly p m).halfmoveClock = (applyPly q m).halfmoveClock := by
    have reset : Resets p m ↔ Resets q m := by simp only [Resets,h.board,cap]
    by_cases hr : Resets p m
    · rw [clock_zero hr,clock_zero (reset.mp hr)]
    rw [clock_succ hr,clock_succ (mt reset.mpr hr),h.clock]
  have ext (a b : Position) (b₁ : a.board = b.board) (b₂ : a.turn = b.turn)
      (b₃ : a.castlingRights = b.castlingRights) (b₄ : a.enPassantTarget = b.enPassantTarget)
      (b₅ : a.halfmoveClock = b.halfmoveClock) : a = b := by
    cases a; cases b; simp_all
  exact ext _ _ ab (congrArg Color.other h.turn) cr target clk

theorem attack (h : ExtraOption p q) (turn : p.turn = c) (w : Threat c p) :
    Threat c q := by
  cases w with
  | mate | defend => contradiction
  | attack _ clock move tree =>
    obtain ⟨ok,eq⟩ := h.simulate move
    exact .attack (h.turn.symm.trans turn) (h.clock ▸ clock) ok (eq ▸ tree)

end ExtraOption
end Chess
