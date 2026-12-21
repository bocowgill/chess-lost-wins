module

public import ChessPerfectPlay.Chess5154.HalfMove

@[expose] public section

/-!
# After one reply the two armies agree again

Reflection normalizes the second move into a White move in the
unchanged lower half. The restored diagram has identical castling
rights on the two sides. The halfmove clocks need not be zero.
-/

namespace Chess.Median

open Mirror

noncomputable def rotated (p : Position) (m : Ply) := pos (applyPly p m)
noncomputable def twin (p : Position) (m : Ply) := applyPly (applyPly p m) (mv m)

variable {b : Board} {p q : Position} {m : Ply} {k : PieceKind} {x : Square}

theorem rotated_turn (init : Base p) (m : Ply) : (rotated p m).turn = .white :=
  (Color.other_other p.turn).trans init.turn

theorem rotated_back (p : Position) (m : Ply) :
    applyPly (rotated p m) m = pos (twin p m) := by
  rw [twin,←Mirror.next,mv_mv]
  rfl

theorem twin_board (p : Position) (m : Ply) :
    (twin p m).board = board (applyBoard (rotated p m) m) := by
  change _ = (pos (applyPly (rotated p m) m)).board
  rw [rotated_back,pos_pos]

theorem twin_rights (p : Position) (m : Ply) :
    (twin p m).castlingRights = rights (nextCastlingRights (rotated p m) m) := by
  change _ = (pos (applyPly (rotated p m) m)).castlingRights
  rw [rotated_back,pos_pos]

theorem Separated.flip (h : Separated b) : Separated (board b) := by
  rintro x v on
  obtain ⟨z,rfl⟩ := (show Function.Involutive sq from sq_sq).surjective x
  rw [view] at on
  cases e : b z with
  | none => rw [e] at on; contradiction
  | some u =>
    rw [e] at on
    cases on
    have step := h z _ e
    rw [low_flip,color,←step]
    cases u.color <;> decide

theorem same (init : Base p) (i : Interior p m k) (x : Square) (lo : Low x) :
    (rotated p m).board x = p.board x := by
  change (applyBoard p m (sq x)).map pc = _
  rw [i.far (by simp [lo])]
  exact congrFun init.mirror.reflect x

theorem Interior.second (i : Interior p m k) (init : Base p) :
    Interior (rotated p m) m k := by
  have sep : Separated (rotated p m).board := (i.side init.mirror.side).flip
  exact ⟨(same init i _ i.low).trans i.src,i.low,i.dest,
    (same init i _ i.dest).trans i.vacant,i.plain,no_ep sep i.low⟩

theorem Interior.reply_right (i : Interior p m k) (init : Base p) (side : CastleSide) :
    (rotated p m).castlingRights.has .white side = p.castlingRights.has .white side := by
  have prev := congrArg (fun r : CastlingRights ↦ r.has .white side) init.rights
  change (rights (nextCastlingRights p m)).has .white side = _
  simp only [nextCastlingRights,i.src,i.vacant,White,removeRookRightAt]
  split_ifs <;> cases side <;> exact prev

theorem restored_rights (init : Base p) (i : Interior p m k) :
    rights (twin p m).castlingRights = (twin p m).castlingRights := by
  have j := i.second init
  rw [twin_rights,rights_rights]
  simp only [nextCastlingRights,j.src,j.vacant]
  change (if k = .king then (rights (nextCastlingRights p m)).removeBoth .white
      else if k = .rook then removeRookRightAt (rights (nextCastlingRights p m)) .white m.src
      else rights (nextCastlingRights p m)) = _
  have eq : (rotated p m).castlingRights = rights (nextCastlingRights p m) := rfl
  rw [eq]
  simp only [nextCastlingRights,i.src,i.vacant,White,removeRookRightAt]
  have e := init.rights
  generalize p.castlingRights = r at e ⊢
  obtain ⟨a,b,c,d⟩ := r
  simp only [rights,CastlingRights.mk.injEq] at e
  obtain ⟨rfl,rfl,_⟩ := e
  split_ifs <;> rfl

theorem twin_low (init : Base p) (i : Interior p m k) (lo : Low x) :
    (twin p m).board x = applyBoard p m x := by
  rw [twin_board]
  change (applyBoard (rotated p m) m (sq x)).map pc = _
  rw [(i.second init).far (by simp [lo])]
  exact congrFun (board_board (applyBoard p m)) x

theorem twin_normal (init : Base p) (i : Interior p m k) :
    applyBoard (rotated p m) m = (twin p m).board := by
  funext s
  by_cases lo : Low s
  · rw [twin_low init i lo]
    exact (i.second init).agree i (same init i) lo
  have hi : Low (sq s) := low_flip.mpr lo
  rw [(i.second init).far lo,twin_board]
  change _ = (applyBoard (rotated p m) m (sq s)).map pc
  rw [(i.second init).agree i (same init i) hi]
  rfl

theorem restored (init : Base p) (i : Interior p m k)
    (shape : PieceMovement p (White k) m) : Base (twin p m) := by
  have symm : board (twin p m).board = (twin p m).board := by
    have e := twin_board p m
    rw [twin_normal init i] at e
    exact e.symm
  have sep : Separated (rotated p m).board := (i.side init.mirror.side).flip
  have sep₂ : Separated (twin p m).board := by
    rw [←twin_normal init i]
    exact (i.second init).side sep
  refine ⟨(Color.other_other p.turn).trans init.turn,⟨symm,sep₂⟩,restored_rights init i,?_⟩
  intro f
  obtain ⟨x,e,row,lo,on⟩ := i.files shape init.pawns f
  exact ⟨x,e,row,lo,(twin_low init i lo).trans on⟩

end Chess.Median
