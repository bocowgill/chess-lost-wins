module

public import ChessPerfectPlay.Chess5154.JoinPawn

@[expose] public section

/-!
# Complete list of one-reply ways to rejoin two opposing attacks

Both first moves and both replies are legal. The pieces match at
the start and turns are opposite. To reach identical armies in one
reply per game, either play both moves literally in opposite orders,
or the two attacks and the two replies all capture. In the latter
case remove both moving men. On each destination the recapturing
unit exactly replaces the original occupant, including piece kind.

This is about boards. If agreement of rights is needed, it is a
separate test in both cases.
-/

namespace Chess.Rejoin

open Cover Roster

def removeTwo (board : Board) (s t : Square) : Board :=
  fun z ↦ if z = s ∨ z = t then none else board z

structure Replace (p : Position) (a x : Ply) : Prop where
  takes : p.board a.dst ≠ none
  returns : x.dst = a.dst
  restored : applyBoard (applyPly p a) x x.dst = p.board a.dst

structure Exchange (p q : Position) (a x b y : Ply) : Prop where
  left : Replace p a x
  right : Replace q b y
  source : a.src = y.src
  other : b.src = x.src
  distinct : a.dst ≠ b.dst

variable {p q : Position} {a x b y : Ply}

theorem Join.both (h : Join p q a x b y) (diff : a ≠ y) : b ≠ x := by
  intro eq
  apply (h.struck diff).2
  rw [h.other_dst diff,eq,h.retake diff]

theorem Join.replace (h : Join p q a x b y) (diff : a ≠ y) : Replace p a x := by
  have eq := h.flip.restore (h.both diff)
  have ret := h.retake diff
  rw [←h.base] at eq
  have old : p.board a.dst ≠ none := by
    obtain ⟨v,on,_⟩ := landed h.reply.1
    rw [←ret,←eq,on]
    simp
  exact ⟨old,ret,by rw [eq,ret]⟩

theorem Join.alternative (h : Join p q a x b y) (diff : a ≠ y) : Exchange p q a x b y :=
  ⟨h.replace diff,h.flip.replace (h.both diff),h.source,h.flip.source,by
    rw [←h.other_dst diff]; exact Ne.symm (h.struck diff).2⟩

theorem Join.classify (h : Join p q a x b y) :
    (a = y ∧ b = x) ∨ Exchange p q a x b y := by
  by_cases eq : a = y
  · exact .inl ⟨eq,Classical.byContradiction fun ne ↦ h.flip.both ne eq⟩
  exact .inr (h.alternative eq)

theorem Replace.captures (h : Replace p a x) (l : IsLegalPly p a) :
    IsCapture p a ∧ IsCapture (applyPly p a) x := by
  obtain ⟨v,on,_⟩ := landed l.1
  exact ⟨.inl h.takes,.inl (by change applyBoard p a x.dst ≠ none; rw [h.returns,on]; simp)⟩

theorem Replace.board (h : Replace p a x) (l : IsLegalPly p a)
    (r : IsLegalPly (applyPly p a) x) :
    applyBoard (applyPly p a) x = removeTwo p.board a.src x.src := by
  have n1 := no_castle l (h.captures l).1
  have n2 := no_castle r (h.captures l).2
  have e1 : ¬Passant p a := fun ⟨_,_,ep⟩ ↦ h.takes ep.2.2.2.1
  have e2 : ¬Passant (applyPly p a) x :=
    fun ep ↦ (passant_pawn l ep r).2.2.2 (h.captures l).1
  funext s
  by_cases z : s = x.src
  · rw [z,vacant r]; simp [removeTwo]
  by_cases hit : s = x.dst
  · have ne : s ≠ a.src := (hit.trans h.returns).trans_ne (Ne.symm l.1.choose_spec.2.2.1)
    rw [hit,h.restored,←h.returns,←hit]
    simp [removeTwo,ne,z]
  rw [off r n2 e2 z hit]
  change applyBoard p a s = _
  by_cases u : s = a.src
  · rw [u,vacant l]; simp [removeTwo]
  rw [off l n1 e1 u (by rwa [←h.returns])]
  simp [removeTwo,u,z]

theorem Exchange.vanish (h : Exchange p q a x b y) (l : IsLegalPly p a)
    (r : IsLegalPly (applyPly p a) x) :
    applyBoard (applyPly p a) x = removeTwo p.board a.src b.src := by
  rw [h.left.board l r,h.other]

theorem Exchange.join (h : Exchange p q a x b y) (base : p.board = q.board)
    (turn : q.turn = p.turn.other) (l : IsLegalPly p a) (r : IsLegalPly (applyPly p a) x)
    (m : IsLegalPly q b) (n : IsLegalPly (applyPly q b) y) : Join p q a x b y := by
  refine ⟨base,turn,l,r,m,n,?_⟩
  rw [h.vanish l r,h.right.board m n,←h.source,base]
  funext s; simp [removeTwo,or_comm]

end Chess.Rejoin
