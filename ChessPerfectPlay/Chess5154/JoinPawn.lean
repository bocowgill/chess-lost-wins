module

public import ChessPerfectPlay.Chess5154.JoinTarget

@[expose] public section

/-!
# Why an off-square pawn capture cannot create a different join

The only remaining apparent exception is a first en passant capture.
To replace the missing pawn, the other pawn would have to get one
rank farther than in the first game, through the capturing pawn.
-/

namespace Chess.Rejoin

open Cover

variable {p q : Position} {a x b y : Ply} {s : Square} {v : Piece} {c : Color}

theorem lost (leg : IsLegalPly p b) (cap : IsCapture p b)
    (on : p.board s = some v) (enemy : v.color ≠ p.turn)
    (gone : applyBoard p b s ≠ some v) (aside : s ≠ b.dst) :
    ∃ w, p.board b.src = some w ∧ IsEnPassant p w b ∧ s = enPassantCapturedSquare b := by
  obtain ⟨w,src,col,_⟩ := leg.1
  have ne : s ≠ b.src := by
    intro eq; rw [eq,src] at on
    cases Option.some.inj on; exact enemy col
  simp only [applyBoard,src,no_castle leg cap _ src,ite_eq_right ne,ite_eq_right aside] at gone
  by_cases alt : IsEnPassant p w b ∧ s = enPassantCapturedSquare b
  · exact ⟨w,src,alt⟩
  exact (gone (by rw [ite_eq_right alt]; exact on)).elim

theorem was_pawn (leg : IsLegalPly p y)
    (arr : applyBoard p y y.dst = some ⟨c,.pawn⟩) :
    p.board y.src = some ⟨c,.pawn⟩ := by
  obtain ⟨v,on,_,_,_,prod,_⟩ := leg.1
  simp only [applyBoard,on,ite_true,Option.some.injEq] at arr
  unfold ValidPromotion at prod
  dsimp only at prod
  split_ifs at prod
  · obtain ⟨k,e,_,ne⟩ := prod
    simp [movedPiece,e] at arr
    exact (ne arr.2).elim
  simp only [movedPiece,prod] at arr
  exact on.trans (congrArg some arr)

theorem advance (leg : IsLegalPly p a) (free : ¬IsCapture p a)
    (pawn : p.board a.src = some ⟨c,.pawn⟩) :
    a.src.file = a.dst.file ∧ PathClear p.board a.src a.dst ∧
      (if c = .white then a.src.rank.val < a.dst.rank.val else a.dst.rank.val < a.src.rank.val) := by
  obtain ⟨v,src,_,_,_,_,shape⟩ := leg.1
  cases Option.some.inj (src.symm.trans pawn)
  rcases shape with ⟨f,_,r⟩|⟨f,_,pass,r⟩|⟨_,_,on,_⟩|hit
  · refine ⟨f,?_,?_⟩
    · intro z through
      simp only [OnOpenSegment,StrictlyBetween,f] at through
      cases c <;> simp only at r <;> omega
    cases c <;> simp at r ⊢ <;> omega
  · refine ⟨f,pass,?_⟩
    cases c <;> simp at r ⊢ <;> rw [r.1,r.2] <;> decide
  · exact (free (.inl (by rw [on]; simp))).elim
  exact (free (.inr ⟨_,pawn,hit⟩)).elim

theorem Join.other_dst (h : Join p q a x b y) (diff : a ≠ y) : y.dst = b.dst := by
  by_contra aside
  obtain ⟨u,on,col⟩ := landed h.answer.1
  have old := (h.restore diff).symm.trans on
  rw [h.base] at old
  have enemy : u.color ≠ q.turn := by rw [col,h.mover,h.turn]; exact Ne.symm (apart _)
  have gone : applyBoard q b y.dst ≠ some u := by
    intro yes
    exact friendly h.answer yes col rfl
  have cap := (h.taking diff).1
  obtain ⟨w,src,ep,atPawn⟩ := lost h.other cap old enemy gone aside
  have empty : (applyPly q b).board y.dst = none := by
    have start : y.dst ≠ b.src := by
      obtain ⟨v,here,turn,_⟩ := h.other.1
      intro eq; rw [eq,here] at old
      cases Option.some.inj old; exact enemy turn
    change applyBoard q b y.dst = _
    simp only [applyBoard,src,ite_eq_right aside,ite_eq_right start,no_castle h.other cap _ src,ite_eq_left (And.intro ep atPawn)]
  have no : ¬IsCapture (applyPly q b) y :=
    not_or.mpr ⟨not_not.mpr empty,h.flip.no_passant⟩
  have free := mt h.capture.mp no
  have same := (congrArg Ply.dst (h.flip.unique free)).trans (h.retake diff)
  have orig : q.board y.dst = some ⟨w.color.other,.pawn⟩ :=
    atPawn.symm ▸ ep.2.2.2.2
  have back := was_pawn h.answer ((h.restore diff).trans (h.base.symm ▸ orig))
  obtain ⟨f,_,first⟩ := advance h.first free (h.same_piece.trans back)
  obtain ⟨g,path,_⟩ := advance h.answer no back
  have line : OnOpenSegment y.src y.dst b.dst := by
    rw [h.source,←same] at f first
    refine .inl ⟨g,f.symm,?_⟩
    have hits := ep.2.1.2
    rw [atPawn]
    cases hc : w.color <;> rw [hc] at hits first <;>
      simp [Color.other,enPassantCapturedSquare,StrictlyBetween] at first hits ⊢ <;> omega
  have contradiction := path _ line
  obtain ⟨_,hit,_⟩ := landed h.other.1
  change applyBoard q b b.dst = none at contradiction
  rw [hit] at contradiction
  cases contradiction

end Chess.Rejoin
