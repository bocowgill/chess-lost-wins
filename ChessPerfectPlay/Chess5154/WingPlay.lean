module

public import ChessPerfectPlay.Chess5154.WingFrame

@[expose] public section

/-!
# A check on files a through c cannot be answered from the reserve
-/

namespace Chess.Small.Wing

variable {q p : Position} {x y k : Square} {v : Piece} {m : Ply}

theorem Display.after (f : Display q p) (i : In m.src) (j : In m.dst)
    (src : q.board m.src = some v) (zero : (applyPly q m).enPassantTarget = none) :
    Display (applyPly q m) (applyPly p m) ∧ (applyPly p m).enPassantTarget = none := by
  have on := (f.same _ i).trans src
  have cast : castleSide? v m = none := by simp [castleSide?,noHome i v.color]
  have eq : IsPawnDoubleAdvance p.board v.color m.src m.dst ↔
      IsPawnDoubleAdvance q.board v.color m.src m.dst := by
    simp only [IsPawnDoubleAdvance,f.same _ j,f.same.clear i j]
  have ep : (applyPly p m).enPassantTarget = none := by
    rw [←zero]
    simp only [applyPly,nextEnPassantTarget,src,on,eq]
    split <;> simp
  refine ⟨⟨?_,?_,?_,congrArg Color.other f.turn,by rw [ep]; simp,zero⟩,ep⟩
  · intro z a
    simp [applyPly,applyBoard,on,src,cast,IsEnPassant,f.quiet _ j,f.off,f.same _ a]
  · intro z out
    have d : z ≠ m.dst := fun e ↦ out (e.symm ▸ j)
    have s : z ≠ m.src := fun e ↦ out (e.symm ▸ i)
    simp [applyPly,applyBoard,src,d,s,cast,IsEnPassant,f.off,f.clear _ out]
  · intro z out w h
    have d : z ≠ m.dst := fun e ↦ out (e.symm ▸ j)
    have s : z ≠ m.src := fun e ↦ out (e.symm ▸ i)
    apply f.outside _ out _
    simpa [applyPly,applyBoard,on,d,s,cast,IsEnPassant,f.quiet _ j] using h

theorem Display.play (f : Display q p) (i : In m.src) (j : In m.dst)
    (ok : IsLegalPly q m) (zero : (applyPly q m).enPassantTarget = none)
    (inside : ∀ k, (applyPly q m).board k = some ⟨q.turn,.king⟩ → Deep k) :
    IsLegalPly p m ∧ Display (applyPly q m) (applyPly p m) ∧
      (applyPly p m).enPassantTarget = none := by
  obtain ⟨_,src,_⟩ := ok.1
  have next := f.after i j src zero
  exact ⟨⟨(f.pseudo i j).mpr ok.1,by rw [f.turn]; exact next.1.safe inside ok.2⟩,next⟩

/-- One witness to a check, entirely within the first three files.
Forbid the defending side's double pushes so the next position is
again clean for a projection. -/
structure Attack (q : Position) (x k : Square) : Prop where
  king : q.board k = some ⟨q.turn,.king⟩
  piece : ∃ v, q.board x = some v ∧ v.color = q.turn.other ∧ PieceAttacks q.board v x k
  here : Deep x
  deep : Deep k
  noJump : ∀ s, q.board s = some ⟨q.turn,.pawn⟩ →
    (q.turn = .white → s.rank ≠ 1) ∧ (q.turn = .black → s.rank ≠ 6)

theorem Attack.active (a : Attack q x k) : InCheck q.board q.turn :=
  ⟨k,a.king,x,a.piece⟩

theorem Attack.localize (a : Attack q x k) (f : Display q p)
    (off : p.enPassantTarget = none) (ok : IsLegalPly p m) : In m.src ∧ In m.dst := by
  have king := (f.same _ a.deep.interior).trans a.king
  rw [←f.turn] at king
  obtain ⟨w,atX,c,check⟩ := a.piece
  have hit := (f.same.attack a.here.interior a.deep.interior).mpr check
  have castle : ∀ u, p.board m.src = some u → u.color = p.turn →
      m.src ≠ kingHome u.color ∨ u.kind ≠ .king := by
    intro u hu _
    by_cases inside : In m.src
    · exact .inl (noHome inside _)
    exact .inr (f.outside _ inside _ hu).notKing
  have ev := Silver.evade ok off king ((f.same _ a.here.interior).trans atX)
    (by rw [f.turn]; exact c) hit castle
  obtain ⟨v,src,_,_,_,_,act⟩ := ok.1
  rcases ev with same|stop
  · rw [same,king,Option.some.injEq] at src
    subst v
    rcases act with step | ⟨_,_,home,_⟩
    · rw [same] at step ⊢
      have dk := a.deep
      simp only [Deep,In,fileDistance,Nat.dist] at dk step ⊢
      omega
    rw [same] at home
    exact (noHome a.deep.interior _ home).elim
  have deep : Deep m.dst := by
    rcases stop with e|h
    · exact e.symm ▸ a.here
    exact a.here.between a.deep h
  refine ⟨?_,deep.interior⟩
  by_contra out
  exact (f.outside _ out _ src).misses out deep act

theorem Attack.counter (a : Attack q x k) (f : Display q p)
    (off : p.enPassantTarget = none) (ok : IsLegalPly p m) :
    IsLegalPly q m ∧ Display (applyPly q m) (applyPly p m) := by
  obtain ⟨i,j⟩ := a.localize f off ok
  have pseudo := (f.pseudo i j).mp ok.1
  obtain ⟨v,src,col,_⟩ := pseudo
  have zero : (applyPly q m).enPassantTarget = none := by
    have ban : ¬(v.kind = .pawn ∧ IsPawnDoubleAdvance q.board v.color m.src m.dst) := by
      rintro ⟨pawn,dbl⟩
      have start : q.board m.src = some ⟨q.turn,.pawn⟩ := by
        simpa [←col,←pawn] using src
      have no := a.noJump _ start
      rw [col] at dbl
      cases t : q.turn <;> rw [t] at no dbl
      · exact no.1 rfl dbl.2.2.2.1
      · exact no.2 rfl dbl.2.2.2.1
    simp only [applyPly,nextEnPassantTarget,src,ite_eq_right ban]
  have next := (f.after i j src zero).1
  refine ⟨⟨(f.pseudo i j).mp ok.1,?_⟩,next⟩
  intro bad
  apply ok.2
  rw [f.turn]
  exact next.check bad

end Chess.Small.Wing
