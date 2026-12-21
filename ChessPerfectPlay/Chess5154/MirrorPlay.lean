module

public import ChessPerfectPlay.Chess5154.MirrorMoves

@[expose] public section

/-!
# Exact symmetry of the reduced game

Every legal ply, the halfmove clock, checkmate and all defensive move
quantifiers are respected by reflecting ranks and swapping colors.
-/

namespace Chess.Mirror

variable {p : Position} {m : Ply} {c : Color}

@[simp] theorem both (r : CastlingRights) (c : Color) :
    (rights r).removeBoth c.other = rights (r.removeBoth c) := by
  cases c <;> rfl

@[simp] theorem remove (r : CastlingRights) (c : Color) (x : Square) :
    removeRookRightAt (rights r) c.other (sq x) = rights (removeRookRightAt r c x) := by
  simp only [removeRookRightAt,rook,sq_inj]
  split_ifs <;> cases c <;> rfl

theorem newRights (p : Position) (m : Ply) :
    nextCastlingRights (pos p) (mv m) = rights (nextCastlingRights p m) := by
  simp only [nextCastlingRights,field,src,dst,view,castling]
  cases p.board m.src with
  | none => rfl
  | some v =>
    cases p.board m.dst <;> simp only [Option.map_some,Option.map_none,kind,color]
    all_goals simp only [both,remove,apply_ite rights]
    split_ifs <;> simp

theorem newTarget (p : Position) (m : Ply) :
    nextEnPassantTarget (pos p) (mv m) = (nextEnPassantTarget p m).map sq := by
  simp only [nextEnPassantTarget,field,src,dst,view]
  cases p.board m.src with
  | none => rfl
  | some v =>
    simp only [Option.map_some,kind,color,double]
    split_ifs <;> cases v.color <;> rfl

@[simp] theorem reset : Resets (pos p) (mv m) ↔ Resets p m := by
  simp only [Resets,IsCapture,field,src,dst,view]
  cases p.board m.src <;> simp

theorem next (p : Position) (m : Ply) :
    applyPly (pos p) (mv m) = pos (applyPly p m) := by
  have timing : (applyPly (pos p) (mv m)).halfmoveClock =
      (applyPly p m).halfmoveClock := by
    by_cases hr : Resets p m
    · rw [clock_zero (reset.mpr hr),clock_zero hr]
    rw [clock_succ (mt reset.mp hr),clock_succ hr,clock]
  have ext (a b : Position) (b₁ : a.board = b.board) (b₂ : a.turn = b.turn)
      (b₃ : a.castlingRights = b.castlingRights) (b₄ : a.enPassantTarget = b.enPassantTarget)
      (b₅ : a.halfmoveClock = b.halfmoveClock) : a = b := by
    cases a
    cases b
    simp_all
  exact ext _ _ apply rfl (newRights _ _) (newTarget _ _) timing

@[simp] theorem moves : HasLegalPly (pos p) ↔ HasLegalPly p := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨mv a,by simpa using legal.mpr h⟩
  · rintro ⟨a,h⟩
    exact ⟨mv a,legal.mpr h⟩

@[simp] theorem mate : IsCheckmate (pos p) ↔ IsCheckmate p := by
  simp [IsCheckmate]

theorem reverse (h : Threat c p) : Threat c.other (pos p) := by
  induction h with
  | mate ht check => exact .mate (mt col_inj.mp ht) (mate.mpr check)
  | @attack p m ht clock hl _ ih =>
    exact .attack (congrArg Color.other ht) clock (legal.mpr hl) (by rw [next]; exact ih)
  | @defend p bad hc hm quiet _ ih =>
    refine .defend (mt col_inj.mp bad) hc (moves.mpr hm) ?_ ?_
    · intro b hb
      obtain ⟨a,rfl⟩ := (show Function.Involutive mv from mv_mv).surjective b
      rw [next,clock]
      exact quiet a (legal.mp hb)
    intro b hb
    obtain ⟨a,rfl⟩ := (show Function.Involutive mv from mv_mv).surjective b
    rw [next]
    exact ih a (legal.mp hb)

@[simp] theorem threat : Threat c.other (pos p) ↔ Threat c p :=
  ⟨fun h ↦ by simpa using reverse h,reverse⟩

theorem cut (c : Color) (p : Position) : Threat.cut c.other (pos p) = Threat.cut c p := by
  classical
  unfold Threat.cut
  have same : (fun n ↦ n = 0 ∨ Threat c.other ((pos p).atClock (n - 1))) =
      (fun n ↦ n = 0 ∨ Threat c (p.atClock (n - 1))) := by
    funext n
    exact propext (or_congr Iff.rfl (threat (c := c) (p := p.atClock (n-1))))
  simp only [same]

@[simp] theorem score (p : Position) : Score.score (pos p) = Score.score p := by
  unfold Score.score
  rw [turn,cut,cut]

/-- The same pieces and rights, with Black to move. This is a comparison
position. Changing the turn alone is not a legal transition. -/
def blackFirst : Position := {initialPosition with turn := .black}

@[simp] theorem start : pos initialPosition = blackFirst := by
  have eq : board initialBoard = initialBoard := by
    funext s
    obtain ⟨f,r⟩ := s
    fin_cases r <;> fin_cases f <;> rfl
  simp only [initialPosition,pos,blackFirst,eq]
  rfl

theorem first_advantage :
    Threat .black blackFirst ↔ Threat .white initialPosition := by
  rw [←start]
  exact threat (c := .white)

theorem second_advantage :
    Threat .white blackFirst ↔ Threat .black initialPosition := by
  rw [←start]
  exact threat (c := .black)

end Chess.Mirror
