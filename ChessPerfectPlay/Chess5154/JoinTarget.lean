module

public import ChessPerfectPlay.Chess5154.JoinSource

@[expose] public section

/-!
# A changed move means the preceding mover was taken

If the first piece still occupied its square, it could only have
arrived there in the other order by the same move. An extra rook
landing during castling cannot explain this observation.
-/

namespace Chess.Rejoin

open Cover

variable {p q : Position} {a x b y : Ply} {s : Square} {v : Piece}

theorem Join.same_piece (h : Join p q a x b y) :
    p.board a.src = (applyPly q b).board y.src := by
  obtain ⟨u,on,_⟩ := h.answer.1
  rw [h.source,(h.origin on).1,on]

theorem Join.survives (h : Join p q a x b y)
    (still : applyBoard (applyPly p a) x a.dst = applyBoard p a a.dst) : a = y := by
  obtain ⟨w,on,col,_,_,prom,_⟩ := h.first.1
  have dest : applyBoard p a a.dst = some (movedPiece w a) := by simp [applyBoard,on]
  rw [h.final,dest] at still
  have ne : (applyPly q b).board a.dst ≠ some (movedPiece w a) := by
    intro old
    have same := (moved_color w a).trans col
    have early := no_gain h.other old (by rw [same,h.turn]; exact Ne.symm (apart _))
    rw [←h.base] at early
    exact friendly h.first early same rfl
  have rule : (movedPiece w a).kind ≠ .rook ∨ Plain (applyPly q b) y := by
    by_cases cast : Plain (applyPly q b) y
    · exact .inr cast
    have k := moves_king h.answer cast (h.same_piece.symm.trans on)
    have none : a.promotion = none := by simpa [ValidPromotion,k] using prom
    exact .inl (by simp [movedPiece,none,k])
  have dst := arrival h.answer still ne rule
  refine decode h.first h.answer h.source dst h.same_piece ?_
  rw [←dst,dest,still]

theorem Join.retake (h : Join p q a x b y) (diff : a ≠ y) :
    x.dst = a.dst := by
  have plain := no_castle h.reply (h.taking diff).2
  have s : a.dst ≠ x.src := by
    intro e
    obtain ⟨u,src,c,_⟩ := h.reply.1
    obtain ⟨w,on,col⟩ := landed h.first.1
    change applyBoard p a x.src = some u at src
    rw [e,src] at on
    cases Option.some.inj on
    exact apart _ (c.symm.trans col)
  by_contra bad
  exact diff (h.survives (off h.reply plain h.no_passant s (Ne.symm bad)))

theorem Join.struck (h : Join p q a x b y) (diff : a ≠ y) :
    Plain p a ∧ y.dst ≠ a.dst := by
  constructor
  · by_contra castle
    obtain ⟨v,on,_,_,_,prom,_⟩ := h.first.1
    have king := moves_king h.first castle on
    have none : a.promotion = none := by simpa [ValidPromotion,king] using prom
    have captured : (applyPly p a).board x.dst = some v := by
      change applyBoard p a x.dst = _
      simp [h.retake diff,applyBoard,on,movedPiece,none]
    exact (allowed h.reply captured).2 king
  intro e
  obtain ⟨u,on,col⟩ := landed h.answer.1
  obtain ⟨v,atX,off⟩ := landed h.reply.1
  rw [←h.final,e,←h.retake diff,atX] at on
  cases Option.some.inj on
  exact apart _ (off.symm.trans (col.trans h.mover))

/-- A non-literal reply restores the exact original piece on its
destination. This is an equality of kinds and colors. -/
theorem Join.restore (h : Join p q a x b y) (diff : a ≠ y) :
    applyBoard (applyPly q b) y y.dst = p.board y.dst := by
  obtain ⟨u,on,col⟩ := landed h.answer.1
  have old := no_gain h.reply (h.final.symm ▸ on)
    (by rw [col,h.mover]; exact Ne.symm (apart _))
  have never := arrival h.first (show applyBoard p a y.dst = _ from old)
  have same : p.board y.dst = some u :=
    Classical.byContradiction fun ne ↦ (h.struck diff).2 (never ne (.inr (h.struck diff).1))
  exact on.trans same.symm

end Chess.Rejoin
