module

public import ChessPerfectPlay.Chess5154.Adaptive

@[expose] public section

/-!
# The extra move can be spent after seeing the first reply

We compare the same board with opposite players to move. No passing
move is added to the rules. The two histories can have different clocks
and en passant data. A legal single step on the extra turn erases both.
-/

namespace Chess.Tempo

open Mirror Opening Exec

structure Opposite (p r : Position) : Prop where
  board : p.board = r.board
  rights : p.castlingRights = r.castlingRights
  white : p.turn = .white
  black : r.turn = .black

def opposite (a x : Ply) := pos (pair (mv x) (mv a))

def comparePair (a x : Ply) : Bool :=
  decide ((pair a x).castlingRights = (opposite a x).castlingRights) &&
    squares.all fun s ↦ decide ((pair a x).board s = (opposite a x).board s)

set_option maxHeartbeats 4000000 in
theorem check :
    (white.all fun a ↦ black.all (comparePair a)) = true := by decide +kernel

theorem flipped {a x : Ply} (ha : a ∈ white) (hx : x ∈ black) :
    Opposite (pair a x) (opposite a x) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp check a ha) x hx
  simp only [comparePair,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨funext (fun s ↦ h.2 _ (mem_squares s)),h.1,rfl,rfl⟩

def startStep (f : BoardIndex) : Ply := ⟨backSq f,midSq f,none⟩

variable {p r q : Position} {f : BoardIndex}

theorem Early.spend (h : Early f p q) (pairing : Opposite p r)
    (ok : ¬InCheck q.board .black) :
    IsLegalPly r (startStep f) ∧ Early f p (applyPly r (startStep f)) := by
  have hs : r.board (startStep f).src = some blackPawn := by
    rw [← pairing.board]; exact h.back
  have hd : r.board (startStep f).dst = none := by
    rw [← pairing.board]; exact h.gap
  have board : applyBoard r (startStep f) = q.board := by
    rw [ordinary_board hs rfl (by simp [blackPawn,castleSide?])
      (by simp [blackPawn,IsEnPassant,PawnAttacks,startStep,backSq,midSq,fileDistance])]
    funext s
    simp only [startStep,←pairing.board]
    split
    next e => rw [e,h.advanced]
    next nm =>
      split
      next e => rw [e,h.empty]
      next nb => exact h.agree _ nb nm
  have rights' : (applyPly r (startStep f)).castlingRights = p.castlingRights := by
    change nextCastlingRights r _ = _
    simp [nextCastlingRights,hs,hd,blackPawn,pairing.rights]
  have turn' : (applyPly r (startStep f)).turn = .white :=
    congrArg Color.other pairing.black
  have ep : (applyPly r (startStep f)).enPassantTarget = none := by
    change nextEnPassantTarget r _ = _
    simp only [nextEnPassantTarget,hs]
    simp [blackPawn,IsPawnDoubleAdvance,startStep,backSq,midSq]
  constructor
  · refine ⟨⟨blackPawn,hs,pairing.black.symm,?_,?_,?_,?_⟩,?_⟩
    · simp [startStep,backSq,midSq]
    · simp [DestinationAllowed,hd]
    · simp [ValidPromotion,blackPawn,startStep,midSq]
    · exact Or.inl ⟨rfl,hd,rfl⟩
    rw [board,pairing.black]
    exact ok
  have after : (applyPly r (startStep f)).board = q.board := board
  refine ⟨⟨h.back,h.gap,?_,?_,?_,pairing.white.trans turn'.symm,rights'.symm⟩,
    turn',?_,h.away,h.leftEP,?_⟩
  · rw [after]; exact h.empty
  · rw [after]; exact h.advanced
  · rw [after]; exact h.agree
  · rw [after]; exact h.home
  simp [ep]

end Chess.Tempo
