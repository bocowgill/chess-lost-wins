module

public import ChessPerfectPlay.Chess5154.Sidestep

@[expose] public section

/-!
# A move made entirely on the home half of the board

The geometric update affects only that half, even when castling.
These elementary footprint lemmas do not assert legality of the reply.
-/

namespace Chess.Median

open Mirror

abbrev White (k : PieceKind) : Piece := ⟨.white,k⟩

def Files (b : Board) : Prop := ∀ f : BoardIndex,
  ∃ x : Square, x.file = f ∧ 0 < x.rank.val ∧ Low x ∧ b x = some (White .pawn)

def Separated (b : Board) : Prop := ∀ x v, b x = some v → (v.color = .white ↔ Low x)

structure Base (p : Position) : Prop where
  turn : p.turn = .white
  mirror : Balanced p.board
  rights : rights p.castlingRights = p.castlingRights
  pawns : Files p.board

structure Interior (p : Position) (m : Ply) (k : PieceKind) : Prop where
  src : p.board m.src = some (White k)
  low : Low m.src
  dest : Low m.dst
  vacant : p.board m.dst = none
  plain : m.promotion = none
  noep : ¬IsEnPassant p (White k) m

variable {p q : Position} {m : Ply} {k : PieceKind} {x y s : Square}

theorem Base.initial : Base initialPosition :=
  ⟨rfl,Balanced.initial,rfl,fun f ↦ ⟨⟨f,1⟩,rfl,by change 0 < (1 : ℕ); decide,by change (1:ℕ) ≤ 3; decide,rfl⟩⟩

theorem middle_low (src : Low x) (dst : Low y) (inside : OnOpenSegment x y s) : Low s := by
  unfold Low at *
  unfold OnOpenSegment StrictlyBetween at inside
  rcases inside with h | ⟨_,e,_⟩ | h
  · omega
  · rw [e]; exact src
  omega

theorem no_ep (sep : Separated p.board) (src : Low m.src) :
    ¬IsEnPassant p (White k) m := by
  intro ep
  have white := (sep _ _ ep.2.2.2.2).mpr src
  contradiction

theorem Base.inside (h : Base p) (leg : IsPseudoLegal p m) (low : Low m.dst) :
    ∃ k, Interior p m k ∧ PieceMovement p (White k) m := by
  obtain ⟨⟨c,k⟩,source,col,_,allowed,promo,shape⟩ := leg
  change c = p.turn at col
  rw [h.turn] at col
  subst c
  have start := (h.mirror.side _ _ source).mp rfl
  have vac : p.board m.dst = none := by
    cases e : p.board m.dst with
    | none => rfl
    | some v =>
      simp only [DestinationAllowed,e,h.turn] at allowed
      exact (Cover.apart .white (allowed.1.symm.trans ((h.mirror.side _ _ e).mpr low))).elim
  have none : m.promotion = Option.none := by
    have no : m.dst.rank ≠ 7 := by
      unfold Low at low
      intro e
      rw [e] at low
      contradiction
    simpa [ValidPromotion,no] using promo
  exact ⟨k,⟨source,start,low,vac,none,no_ep h.mirror.side start⟩,shape⟩

theorem Interior.no_capture (i : Interior p m k) : ¬IsCapture p m := by
  rintro (hit|⟨v,on,ep⟩)
  · exact hit i.vacant
  rw [i.src] at on
  cases on
  exact i.noep ep

theorem Interior.effect (i : Interior p m k) (s : Square) :
    applyBoard p m s =
      if s = m.dst then some (White k) else if s = m.src then none
      else match castleSide? (White k) m with
        | none => p.board s
        | some side =>
          if s = castleRookDestination .white side then some (White .rook)
          else if s = rookHome .white side then none else p.board s := by
  cases e : castleSide? (White k) m <;>
    simp only [applyBoard,i.src,movedPiece,i.plain,e,i.noep,false_and,ite_false]

theorem Interior.far (i : Interior p m k) (hi : ¬Low s) :
    applyBoard p m s = p.board s := by
  have a : s ≠ m.dst := fun e ↦ hi (e.symm ▸ i.dest)
  have b : s ≠ m.src := fun e ↦ hi (e.symm ▸ i.low)
  rw [i.effect,ite_eq_right a,ite_eq_right b]
  cases castleSide? (White k) m with
  | none => rfl
  | some side =>
    have hd : s ≠ castleRookDestination .white side := by
      rintro rfl; exact hi (by cases side <;> unfold Low <;> decide)
    have hs : s ≠ rookHome .white side := by
      rintro rfl; exact hi (by cases side <;> unfold Low <;> decide)
    simp [hd,hs]

theorem Interior.agree (i : Interior p m k) (j : Interior q m k)
    (same : ∀ s, Low s → p.board s = q.board s) (lo : Low s) :
    applyBoard p m s = applyBoard q m s := by
  rw [i.effect,j.effect,same s lo]

theorem Interior.side (i : Interior p m k) (sep : Separated p.board) :
    Separated (applyBoard p m) := by
  intro z v hv
  by_cases d : Low z
  · refine ⟨fun _ ↦ d,fun _ ↦ ?_⟩
    rw [i.effect] at hv
    cases e : castleSide? (White k) m <;> simp only [e] at hv <;> split_ifs at hv <;>
      first | exact (sep _ _ hv).mpr d | (cases hv; rfl)
  rw [i.far d] at hv
  exact sep _ _ hv

theorem Interior.files (i : Interior p m k) (motion : PieceMovement p (White k) m)
    (full : Files p.board) : Files (applyBoard p m) := by
  intro f
  obtain ⟨z,file,pos,lo,hz⟩ := full f
  by_cases eq : z = m.src
  · subst z
    rw [i.src] at hz
    cases hz
    have step : m.src.file = m.dst.file ∧ 0 < m.dst.rank.val := by
      change IsPawnAdvance _ _ _ _ ∨ IsPawnDoubleAdvance _ _ _ _ ∨
        IsPawnCapture _ _ _ _ ∨ IsEnPassant _ _ _ at motion
      rcases motion with ⟨ff,_,r⟩ | ⟨ff,_,_,_,r⟩ | ⟨_,v,cap,_⟩ | ep
      · change m.src.rank.val + 1 = m.dst.rank.val at r
        exact ⟨ff,by omega⟩
      · exact ⟨ff,by rw [r]; decide⟩
      · rw [i.vacant] at cap; contradiction
      exact (i.noep ep).elim
    exact ⟨_,step.1.symm.trans file,step.2,i.dest,by simp [i.effect]⟩
  have ne : z ≠ m.dst := by rintro rfl; rw [i.vacant] at hz; contradiction
  refine ⟨_,file,pos,lo,?_⟩
  rw [i.effect,ite_eq_right ne,ite_eq_right eq]
  cases castleSide? (White k) m with
  | none => exact hz
  | some side =>
    have hd : z ≠ castleRookDestination .white side := by
      rintro rfl; cases side <;> contradiction
    have hs : z ≠ rookHome .white side := by
      rintro rfl; cases side <;> contradiction
    simp [hd,hs,hz]

end Chess.Median
