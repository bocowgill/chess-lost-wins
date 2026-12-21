module

public import ChessPerfectPlay.Chess5154.Vacated

@[expose] public section

/-!
# The before and after placement of one army determines its ply
-/

namespace Chess.Rejoin

open Cover

variable {p q : Position} {m n : Ply} {v : Piece}

theorem decode (l : IsLegalPly p m) (r : IsLegalPly q n)
    (src : m.src = n.src) (dst : m.dst = n.dst)
    (pre : p.board m.src = q.board n.src)
    (post : applyBoard p m m.dst = applyBoard q n n.dst) : m = n := by
  obtain ⟨w,pc,_,_,_,prod,_⟩ := l.1
  obtain ⟨u,on,_,_,_,other,_⟩ := r.1
  cases Option.some.inj (pc.symm.trans (pre.trans on))
  simp only [applyBoard,pc,on,ite_true,Option.some.injEq] at post
  have same : m.promotion = n.promotion := by
    unfold ValidPromotion at prod other
    rw [dst] at prod
    dsimp only at prod other
    split_ifs at prod other
    · obtain ⟨k,hk,_⟩ := prod
      obtain ⟨j,hj,_⟩ := other
      simp [movedPiece,hk,hj] at post
      exact hk.trans ((congrArg some post).trans hj.symm)
    exact prod.trans other.symm
  cases m; cases n
  simp only at src dst same; subst_vars; rfl

theorem moves_king (leg : IsLegalPly p m) (castle : ¬Plain p m)
    (src : p.board m.src = some v) : v.kind = .king := by
  by_contra no
  apply castle
  intro u on
  cases Option.some.inj (on.symm.trans src)
  obtain ⟨w,here,_,_,_,_,shape⟩ := leg.1
  cases Option.some.inj (here.symm.trans src)
  cases e : castleSide? v m with
  | none => rfl
  | some => exact (no (Progress.castle_info e shape).1).elim

theorem identify (l : IsLegalPly p m) (r : IsLegalPly q n)
    (eq : p.turn = q.turn) (pre : Own p.turn p.board q.board)
    (post : Own p.turn (applyBoard p m) (applyBoard q n))
    (ok : Plain q n ∨ ¬Plain p m) : m = n := by
  obtain ⟨w,on,col,_,_,prod,_⟩ := l.1
  have was := (pre _ _ col).mp on
  have start : m.src = n.src := by
    by_contra ne
    have alt : w.kind ≠ .rook ∨ Plain q n := by
      rcases ok with plain | cas
      · exact .inr plain
      exact .inl (by rw [moves_king l cas on]; decide)
    have stays := remains r was (col.trans eq) ne alt
    have h := (post _ _ col).mpr stays
    rw [vacant l] at h; cases h
  have now : applyBoard p m m.dst = some (movedPiece w m) := by simp [applyBoard,on]
  have pc := (post _ _ ((moved_color w m).trans col)).mp now
  have dest : m.dst = n.dst := by
    have alt : (movedPiece w m).kind ≠ .rook ∨ Plain q n := by
      rcases ok with plain|cas
      · exact .inr plain
      have k := moves_king l cas on
      have no : m.promotion = none := by simpa [ValidPromotion,k] using prod
      exact .inl (by simp [movedPiece,no,k])
    exact arrival r pc (fun e ↦ friendly l ((pre _ _ ((moved_color w m).trans col)).mpr e)
      ((moved_color w m).trans col) rfl) alt
  exact decode l r start dest (by rw [←start,on,was]) (by rw [←dest,now,pc])

theorem same_move (l : IsLegalPly p m) (r : IsLegalPly q n)
    (eq : p.turn = q.turn) (pre : Own p.turn p.board q.board)
    (post : Own p.turn (applyBoard p m) (applyBoard q n)) : m = n := by
  by_cases a : Plain p m
  · rw [eq] at pre post
    exact (identify r l eq.symm pre.symm post.symm (.inl a)).symm
  exact identify l r eq pre post (.inr a)

end Chess.Rejoin
