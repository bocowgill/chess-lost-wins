module

public import ChessPerfectPlay.Chess5154.ReadMove

@[expose] public section

/-!
# Reaching the same board in the two move orders

Let P and Q have the same men and opposite turns. In P play a,x.
In Q play b,y. A join asks only that the final men agree, so the
necessary conditions here also apply if castling rights must agree.
The clocks and en passant fields may differ throughout.
-/

namespace Chess.Rejoin

open Cover Roster

structure Join (p q : Position) (a x b y : Ply) : Prop where
  base : p.board = q.board
  turn : q.turn = p.turn.other
  first : IsLegalPly p a
  reply : IsLegalPly (applyPly p a) x
  other : IsLegalPly q b
  answer : IsLegalPly (applyPly q b) y
  final : applyBoard (applyPly p a) x = applyBoard (applyPly q b) y

variable {p q : Position} {a x b y : Ply} {s : Square} {v : Piece}

theorem Join.flip (h : Join p q a x b y) : Join q p b y a x :=
  ⟨h.base.symm,by rw [h.turn,Color.other_other],h.other,h.answer,h.first,h.reply,h.final.symm⟩

theorem Join.mover (h : Join p q a x b y) : (applyPly q b).turn = p.turn := h.flip.turn.symm

/-- In the two orders, each color makes exactly the same number
of captures. The men taken may differ. -/
theorem Join.capture (h : Join p q a x b y) :
    IsCapture p a ↔ IsCapture (applyPly q b) y := by
  have ox := moving h.reply
  have ob := moving h.other
  change count p.turn.other (applyBoard (applyPly p a) x) = count p.turn.other (applyPly p a).board at ox
  rw [h.final] at ox
  rw [h.turn,←h.base] at ob
  constructor
  · intro yes
    by_contra no
    have le := captured h.first yes
    have eq := untouched p.turn.other h.answer no
    rw [ob] at eq
    change count p.turn.other (applyBoard (applyPly q b) y) = _ at eq
    omega
  intro yes
  by_contra no
  have le := captured h.answer yes
  rw [h.mover,ob] at le
  have eq := untouched p.turn.other h.first no
  change count p.turn.other (applyBoard (applyPly q b) y) + 1 = _ at le
  omega

/-- If the other color made no capture, this color's two moves
have to agree, even if one of them is a castle or a promotion. -/
theorem Join.unique (h : Join p q a x b y) (free : ¬IsCapture q b) : a = y := by
  have oq : p.turn ≠ q.turn := by rw [h.turn]; exact Ne.symm (apart _)
  have op : p.turn ≠ (applyPly p a).turn := Ne.symm (apart _)
  have pre := no_loss h.other free oq
  have post := no_loss h.reply (mt h.flip.capture.mpr free) op
  rw [←h.base] at pre
  rw [h.final] at post
  exact same_move h.first h.answer h.mover.symm pre post

theorem Join.quiet (h : Join p q a x b y) (l : ¬IsCapture p a) (r : ¬IsCapture q b) :
    a = y ∧ b = x := ⟨h.unique r,h.flip.unique l⟩

theorem no_castle (leg : IsLegalPly p a) (yes : IsCapture p a) : Plain p a := by
  intro v on
  obtain ⟨w,src,_,_,_,_,shape⟩ := leg.1
  cases Option.some.inj (on.symm.trans src)
  cases h : castleSide? v a with
  | none => rfl
  | some =>
    obtain ⟨king,_,_,_,empty⟩ := Progress.castle_info h shape
    simp [IsCapture,empty,src,IsEnPassant,king] at yes

theorem passant_pawn (leg : IsLegalPly p a) (ep : Passant (applyPly p a) x)
    (reply : IsLegalPly (applyPly p a) x) :
    enPassantCapturedSquare x = a.dst ∧ p.board a.dst = none ∧ p.board x.dst = none ∧
    ¬IsCapture p a := by
  obtain ⟨w,src,c,_,_,_,_⟩ := leg.1
  obtain ⟨v,on,_,hit,target,_⟩ := ep
  obtain ⟨u,here,col,_⟩ := reply.1
  cases Option.some.inj (on.symm.trans here)
  change v.color = p.turn.other at col
  rw [←c] at col
  change nextEnPassantTarget p a = _ at target
  simp only [nextEnPassantTarget,src] at target
  split_ifs at target with double
  obtain ⟨kind,file,dest,clear,rank⟩ := double
  have middle : OnOpenSegment a.src a.dst x.dst := by
    refine .inl ⟨file,?_,?_⟩
    · cases h : w.color <;> rw [h] at target <;> rw [←Option.some.inj target]
    cases h : w.color <;> rw [h] at target rank <;>
      rw [←Option.some.inj target,rank.1,rank.2] <;> norm_num [StrictlyBetween]
  refine ⟨?_,dest,clear _ middle,?_⟩
  · have f : x.dst.file = a.dst.file := by
      cases h : w.color <;> rw [h] at target <;>
        exact (congrArg Square.file (Option.some.inj target).symm).trans file
    have r := hit.2
    rw [col] at r
    have sr : x.src.rank = a.dst.rank := by
      cases h : w.color <;> rw [h] at r rank target <;>
        rw [←Option.some.inj target] at r <;> rw [rank.2,Fin.ext_iff] <;>
          norm_num [Color.other] at r ⊢ <;> omega
    exact (by cases x; cases a; simp only [enPassantCapturedSquare] at f sr ⊢; simp [f,sr])
  intro cap
  rcases cap with taken|⟨v,atV,pass⟩
  · exact taken dest
  cases Option.some.inj (src.symm.trans atV)
  have attack := pass.2.1.1
  simp [fileDistance,file] at attack

/-- A reply in a join can never be an en passant capture. It
would take the preceding double push. The color making the double
push captures nothing, so the opposite moves must be identical.
At the start neither the target nor the captured pawn was there. -/
theorem Join.no_passant (h : Join p q a x b y) : ¬Passant (applyPly p a) x := by
  intro ep
  obtain ⟨gone,empty,dest,free⟩ := passant_pawn h.first ep h.reply
  have same := h.flip.unique free
  have cap := h.flip.capture.mpr (.inr ep)
  rw [same] at cap
  rcases cap with on | ⟨_,_,hit⟩
  · exact on (h.base ▸ dest)
  have pawn := hit.2.2.2.2
  rw [gone,←h.base,empty] at pawn
  cases pawn

end Chess.Rejoin
