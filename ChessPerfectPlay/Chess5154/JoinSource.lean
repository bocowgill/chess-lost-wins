module

public import ChessPerfectPlay.Chess5154.JoinBoard

@[expose] public section

/-!
# The new reply has to start from the same square

If a move is not literally copied, the opposite color makes a
capture in each order. The reply cannot remove a unit and leave
a vacancy at the captured square. Use that fact at the reply's
source in the other order. If the first move is a castle, track
the king. A king's disappearance cannot be explained by a capture.
-/

namespace Chess.Rejoin

open Cover

variable {p q : Position} {a x b y : Ply} {s : Square} {v : Piece} {c : Color}

theorem off (leg : IsLegalPly p a) (normal : Plain p a) (no : ¬Passant p a)
    (src : s ≠ a.src) (dst : s ≠ a.dst) : applyBoard p a s = p.board s := by
  obtain ⟨w,atW,_⟩ := leg.1
  have e : ¬IsEnPassant p w a := fun h ↦ no ⟨_,atW,h⟩
  simp [applyBoard,atW,src,dst,normal _ atW,e]

theorem king_kept (leg : IsLegalPly p a) (on : p.board s = some ⟨c,.king⟩)
    (ne : c ≠ p.turn) : applyBoard p a s = some ⟨c,.king⟩ := by
  obtain ⟨w,src,col,_,_,_,shape⟩ := leg.1
  have origin : s ≠ a.src := fun eq ↦ by
    rw [eq,src] at on; cases Option.some.inj on; exact ne col
  have dest : s ≠ a.dst := fun eq ↦ (allowed leg (eq ▸ on)).2 rfl
  simp only [applyBoard,src,ite_eq_right origin,ite_eq_right dest]
  cases k : castleSide? w a with
  | some side =>
    have d : s ≠ castleRookDestination w.color side := by
      intro eq; rw [eq,History.rook_target_empty k shape] at on; cases on
    have r : s ≠ rookHome w.color side := by
      intro eq; rw [eq,(Progress.castle_info k shape).2.2.2.1] at on; cases on
    simp [d,r,on]
  | none =>
    simp only
    split_ifs with hit
    · rw [hit.2,hit.1.2.2.2.2] at on; cases on
    exact on

theorem Join.taking (h : Join p q a x b y) (different : a ≠ y) :
    IsCapture q b ∧ IsCapture (applyPly p a) x := by
  have cap := Classical.byContradiction fun no ↦ different (h.unique no)
  exact ⟨cap,h.flip.capture.mp cap⟩

/-- Whatever the moves were, the reply's source square was
initially occupied by a piece of its own color. -/
theorem Join.origin (h : Join p q a x b y) (on : (applyPly q b).board y.src = some v) :
    p.board y.src = some v ∧ v.color = p.turn := by
  obtain ⟨w,src,col,_⟩ := h.answer.1
  cases Option.some.inj (src.symm.trans on)
  have eq := col.trans h.mover
  rw [h.base]
  exact ⟨no_gain h.other on (by rw [eq,h.turn]; exact Ne.symm (apart _)),eq⟩

theorem Join.source (h : Join p q a x b y) : a.src = y.src := by
  by_cases yes : a = y
  · rw [yes]
  by_contra ne
  by_cases plain : Plain p a
  · obtain ⟨w,on,_⟩ := h.answer.1
    obtain ⟨was,col⟩ := h.origin on
    have still := remains h.first was col (Ne.symm ne) (.inr plain)
    have cap := (h.taking yes).2
    have middle : (applyPly p a).board y.src = some w := still
    have first : y.src ≠ x.src := by
      obtain ⟨v,onX,turn,_⟩ := h.reply.1
      intro eq; rw [eq,onX] at middle; cases Option.some.inj middle
      exact apart _ (turn.symm.trans col)
    have last : y.src ≠ x.dst := by
      intro eq
      have endSq := vacant h.answer
      rw [←h.final,eq] at endSq
      obtain ⟨_,arr,_⟩ := landed h.reply.1
      rw [endSq] at arr; cases arr
    have cell := off h.reply (no_castle h.reply cap) h.no_passant first last
    rw [h.final,vacant h.answer,middle] at cell; cases cell
  obtain ⟨⟨c,k⟩,src,col,_⟩ := h.first.1
  have king : k = .king := moves_king h.first plain src
  subst k
  change c = p.turn at col
  have through : (applyPly q b).board a.src = some ⟨c,.king⟩ :=
    king_kept h.other (h.base ▸ src) (by rw [col,h.turn]; exact Ne.symm (apart _))
  have final := remains h.answer through (col.trans h.mover.symm) ne (.inl (by simp))
  rw [←h.final] at final
  have before := no_gain h.reply final (by
    change c ≠ p.turn.other; rw [col]; exact Ne.symm (apart _))
  change applyBoard p a a.src = _ at before
  rw [vacant h.first] at before; cases before

end Chess.Rejoin
