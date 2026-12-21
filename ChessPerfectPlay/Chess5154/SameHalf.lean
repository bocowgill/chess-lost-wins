module

public import ChessPerfectPlay.Chess5154.Reflect

@[expose] public section

/-!
# When a move can be transplanted to another board

The two positions only have to agree on White's half and White's
castling rights. If both armies stay on their own side, any failure
of a home transfer comes from a king-safety test.
-/

namespace Chess.Relay

open Median Mirror

structure Alike (p q : Position) : Prop where
  pieces : ∀ x, Low x → p.board x = q.board x
  rights : ∀ s, p.castlingRights.has .white s = q.castlingRights.has .white s

variable {p q r : Position} {m : Ply} {k : PieceKind}

@[symm] theorem Alike.symm (h : Alike p q) : Alike q p :=
  ⟨fun _ hx ↦ (h.pieces _ hx).symm,fun s ↦ (h.rights s).symm⟩

@[trans] theorem Alike.trans (h : Alike p q) (e : Alike q r) : Alike p r :=
  ⟨fun _ hx ↦ (h.pieces _ hx).trans (e.pieces _ hx),fun s ↦ (h.rights s).trans (e.rights s)⟩

theorem Alike.files (h : Alike p q) (hp : Files p.board) : Files q.board := by
  intro f
  obtain ⟨z,hf,lower,upper,pawn⟩ := hp f
  exact ⟨z,hf,lower,upper,(h.pieces z upper).symm.trans pawn⟩

theorem interior (t : p.turn = .white) (sep : Separated p.board)
    (leg : IsPseudoLegal p m) (low : Low m.dst) :
    ∃ k, Interior p m k ∧ PieceMovement p (White k) m := by
  obtain ⟨⟨c,k⟩,source,col,_,allowed,promo,shape⟩ := leg
  change c = p.turn at col
  rw [t] at col
  subst c
  have start := (sep _ _ source).mp rfl
  have vac : p.board m.dst = none := by
    cases e : p.board m.dst with
    | none => rfl
    | some v =>
      simp only [DestinationAllowed,e,t] at allowed
      exact (Cover.apart .white (allowed.1.symm.trans ((sep _ _ e).mpr low))).elim
  have none : m.promotion = Option.none := by
    have no : m.dst.rank ≠ 7 := by
      unfold Low at low
      intro e
      rw [e] at low
      contradiction
    simpa [ValidPromotion,no] using promo
  exact ⟨k,⟨source,start,low,vac,none,no_ep sep start⟩,shape⟩

theorem aligned (i : Interior p m k) : Alike (rotated p m) (pos p) := by
  constructor
  · intro x lo
    change (applyBoard p m (sq x)).map pc = (p.board (sq x)).map pc
    rw [i.far (by simp [lo])]
  intro s
  change (rights (nextCastlingRights p m)).has .white s = (rights p.castlingRights).has .white s
  simp only [nextCastlingRights,i.src,i.vacant,White,removeRookRightAt]
  split_ifs <;> cases s <;> rfl

theorem Alike.copy (h : Alike p q) (sep : Separated q.board) (i : Interior p m k) :
    Interior q m k :=
  ⟨(h.pieces _ i.low).symm.trans i.src,i.low,i.dest,(h.pieces _ i.dest).symm.trans i.vacant,
    i.plain,no_ep sep i.low⟩

theorem Alike.update (h : Alike p q) (i : Interior p m k) (j : Interior q m k) :
    Alike (applyPly p m) (applyPly q m) := by
  refine ⟨fun _ lo ↦ i.agree j h.pieces lo,?_⟩
  intro s
  have e := h.rights s
  change (nextCastlingRights p m).has .white s = (nextCastlingRights q m).has .white s
  simp only [nextCastlingRights,i.src,j.src,i.vacant,j.vacant,White,removeRookRightAt]
  split_ifs <;> cases s <;> first | exact e | rfl

def Hazard (q : Position) (m : Ply) : Prop :=
  InCheck (applyBoard q m) .white ∨
    ∃ s, q.board m.src = some (White .king) ∧ m.src = kingHome .white ∧
    m.dst = castleKingDestination .white s ∧
    (IsAttackedBy q.board .black m.src ∨
      IsAttackedBy q.board .black (castleKingTransit .white s))

theorem Alike.castle (h : Alike p q) (tp : p.turn = .white) (tq : q.turn = .white)
    (i : Interior p m .king) (safe : ¬Hazard q m)
    (play : IsCastling p (White .king) m) : IsCastling q (White .king) m := by
  rw [IsCastling,tp] at play
  rw [IsCastling,tq]
  obtain ⟨s,e,home,dst,right,rook,clear,_⟩ := play
  have low : Low (rookHome .white s) := by cases s <;> unfold Low <;> decide
  have no : ¬(IsAttackedBy q.board .black m.src ∨
      IsAttackedBy q.board .black (castleKingTransit .white s)) :=
    fun bad ↦ safe (.inr ⟨s,(h.pieces _ i.low).symm.trans i.src,home,dst,bad⟩)
  refine ⟨s,e,home,dst,(h.rights s).symm.trans right,(h.pieces _ low).symm.trans rook,
    ?_,not_or.mp no⟩
  exact fun x inside ↦ (h.pieces _ (middle_low i.low low inside)).symm.trans (clear x inside)

theorem Alike.transplant (h : Alike p q) (tp : p.turn = .white) (tq : q.turn = .white)
    (sp : Separated p.board) (sq : Separated q.board) (leg : IsLegalPly p m)
    (lo : Low m.dst) (safe : ¬Hazard q m) : IsLegalPly q m := by
  obtain ⟨k,i,motion⟩ := interior tp sp leg.1 lo
  have j := h.copy sq i
  obtain ⟨v,on,_,ne,_,pr,_⟩ := leg.1
  rw [i.src] at on
  cases on
  refine ⟨⟨_,j.src,tq.symm,ne,by simp [DestinationAllowed,j.vacant],pr,?_⟩,
    fun bad ↦ safe (.inl (tq ▸ bad))⟩
  have path (cl : PathClear p.board m.src m.dst) : PathClear q.board m.src m.dst :=
    fun x mid ↦ (h.pieces _ (middle_low i.low i.dest mid)).symm.trans (cl x mid)
  cases k <;> simp only [PieceMovement,White] at motion ⊢
  · exact motion.imp_right (h.castle tp tq i safe)
  · exact ⟨motion.1,path motion.2⟩
  · exact ⟨motion.1,path motion.2⟩
  · exact ⟨motion.1,path motion.2⟩
  · exact motion
  rcases motion with u|u|⟨_,_,cap,_⟩|ep
  · exact .inl ⟨u.1,j.vacant,u.2.2⟩
  · exact .inr (.inl ⟨u.1,j.vacant,path u.2.2.1,u.2.2.2⟩)
  · rw [i.vacant] at cap; contradiction
  exact (i.noep ep).elim

end Chess.Relay
