module

public import ChessPerfectPlay.Chess5154.Collision

@[expose] public section

/-!
# Reading the fate of one castling right

A legal ply removes an existing right precisely on a king move
by its owner, motion of the corresponding home rook, or a capture
of that home rook. A surviving home rook attached to such a
right is still there after the move.
-/

namespace Chess.Rejoin

open Comparison

variable {c d : Color} {p q : Position} {m : Ply} {k : CastleSide} {x : Square}

theorem both_iff (r : CastlingRights) (d : Color) :
    (r.removeBoth d).has c k = true ↔ r.has c k = true ∧ d ≠ c := by
  cases c <;> cases d <;> cases k <;> simp [CastlingRights.removeBoth,
    CastlingRights.removeKingside,CastlingRights.removeQueenside,CastlingRights.has]

theorem rook_iff (r : CastlingRights) (d : Color) (x : Square) :
    (removeRookRightAt r d x).has c k = true ↔
      r.has c k = true ∧ ¬(d = c ∧ x = rookHome c k) := by
  by_cases e : d = c
  · subst d
    have ne : rookHome c .kingside ≠ rookHome c .queenside := by cases c <;> decide
    unfold removeRookRightAt
    split_ifs <;> cases c <;> cases k <;> simp_all only [CastlingRights.removeKingside,
      CastlingRights.removeQueenside,CastlingRights.has] <;> grind
  unfold removeRookRightAt
  split_ifs <;> cases d <;> cases c <;> cases k <;> simp_all [CastlingRights.removeKingside,
    CastlingRights.removeQueenside,CastlingRights.has]

def Active (c : Color) (k : CastleSide) (p : Position) := p.castlingRights.has c k = true

def Off (c : Color) (k : CastleSide) (s : Square) (v : Option Piece) :=
  ¬(v = some ⟨c,.rook⟩ ∧ s = rookHome c k)

theorem active_iff (l : IsLegalPly p m) :
    Active c k (applyPly p m) ↔ Active c k p ∧
      p.board m.src ≠ some ⟨c,.king⟩ ∧ Off c k m.src (p.board m.src) ∧
      Off c k m.dst (p.board m.dst) := by
  obtain ⟨v,src,_⟩ := l.1
  change (nextCastlingRights p m).has c k = true ↔ _
  have source :
      (if v.kind = .king then p.castlingRights.removeBoth v.color else
        if v.kind = .rook then removeRookRightAt p.castlingRights v.color m.src
        else p.castlingRights).has c k = true ↔
      Active c k p ∧ some v ≠ some ⟨c,.king⟩ ∧ Off c k m.src (some v) := by
    obtain ⟨a,b⟩ := v
    cases b <;> simp [both_iff,rook_iff,Active,Off]
  unfold nextCastlingRights
  rw [src]
  cases hd : p.board m.dst with
  | none => simpa [Off] using source
  | some u =>
    cases u with
    | mk a b =>
      cases b <;> simp only [Option.some.injEq,Piece.mk.injEq,ite_false,ite_true,
        reduceCtorEq,rook_iff,source,Off] <;> simp [and_assoc]

theorem retained (l : IsLegalPly p m) (yes : Active c k (applyPly p m))
    (on : p.board (rookHome c k) = some ⟨c,.rook⟩) :
    applyBoard p m (rookHome c k) = some ⟨c,.rook⟩ := by
  obtain ⟨_,king,orig,finish⟩ := (active_iff l).mp yes
  have ne : rookHome c k ≠ m.src := fun e ↦ orig ⟨e ▸ on,e.symm⟩
  have dst : rookHome c k ≠ m.dst := fun e ↦ finish ⟨e ▸ on,e.symm⟩
  obtain ⟨v,src,_,_,_,_,move⟩ := l.1
  have nop : ¬ (IsEnPassant p v m ∧ rookHome c k = enPassantCapturedSquare m) := by
    rintro ⟨ep,eq⟩
    rw [eq,ep.2.2.2.2] at on
    cases on
  cases e : castleSide? v m with
  | none => simp [applyBoard,src,e,dst,ne,nop,on]
  | some side =>
    have color : v.color ≠ c := by
      intro eq
      have kind := (Progress.castle_info e move).1
      apply king
      rw [src]
      cases v; simp_all
    have n : rookHome c k ≠ rookHome v.color side := by
      generalize v.color = a at *
      cases a <;> cases c <;> cases k <;> cases side <;> first | contradiction | decide
    have t : rookHome c k ≠ castleRookDestination v.color side := by
      generalize v.color = a
      cases a <;> cases c <;> cases k <;> cases side <;> decide
    simp [applyBoard,src,e,dst,ne,n,t,on]

theorem no_new (l : IsLegalPly p m) (ne : rookHome c k ≠ m.dst)
    (on : applyBoard p m (rookHome c k) = some ⟨c,.rook⟩) :
    p.board (rookHome c k) = some ⟨c,.rook⟩ := by
  obtain ⟨v,src,_⟩ := l.1
  have t : ∀ s, rookHome c k ≠ castleRookDestination v.color s := by
    generalize v.color = a
    intro s
    cases a <;> cases c <;> cases k <;> cases s <;> decide
  cases e : castleSide? v m <;> simp only [applyBoard,src,e,ite_eq_right ne] at on <;>
    split_ifs at on <;> first | exact on | exact (t _ (by assumption)).elim

end Chess.Rejoin
