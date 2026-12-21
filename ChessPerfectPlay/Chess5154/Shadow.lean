module

public import ChessPerfectPlay.Chess5154.Tandem
public import ChessPerfectPlay.Chess5154.Synchronize
public import ChessPerfectPlay.Chess5154.Attrition

@[expose] public section

/-!
# A single pawn step between two games

Both games are real histories with a Black win. Reverse colors and ranks
in the longer one, so that the two winners now oppose each other.
Every successful simultaneous step adds one ply to each real game.
No table entry for a shifted board is presumed true.
-/

namespace Chess.Shadow

open Mirror Tempo Tandem

def single (f : BoardIndex) : Ply := ⟨backSq f,midSq f,none⟩

theorem flip_one (f : BoardIndex) : mv (one f) = single f := by
  fin_cases f <;> rfl

def Setup (f : BoardIndex) (p : Position) : Prop :=
  p.board (backSq f) = some blackPawn ∧ p.board (midSq f) = none

structure Offset (f : BoardIndex) (p q : Position) : Prop extends Marker f p q where
  ep : (p.turn = .white ∧ q.enPassantTarget = none) ∨ p.enPassantTarget = q.enPassantTarget

structure Pairing (f : BoardIndex) (g h : Game) : Prop where
  left : Reachable g
  right : Reachable h
  long : h.previous.length = g.previous.length + 1
  offset : Offset f g.current (pos h.current)
  win : WinsFrom .black g
  win' : WinsFrom .black h

variable {f : BoardIndex} {p q : Position} {g h : Game} {m : Ply}

theorem shifted (s : Setup f p) :
    (applyPly p (single f)).board = (fun x ↦ if x = midSq f then some blackPawn
      else if x = backSq f then none else p.board x) ∧
    (applyPly p (single f)).castlingRights = p.castlingRights ∧
    (applyPly p (single f)).enPassantTarget = none := by
  have src : p.board (single f).src = some blackPawn := s.1
  have dst : p.board (single f).dst = none := s.2
  refine ⟨ordinary_board src rfl (by simp [castleSide?,blackPawn]) ?_,?_,?_⟩
  · simp [IsEnPassant,PawnAttacks,fileDistance,single,midSq,backSq]
  · change nextCastlingRights p (single f) = _
    simp [nextCastlingRights,src,dst,blackPawn]
  · change nextEnPassantTarget p (single f) = _
    simp only [nextEnPassantTarget,src]
    simp [IsPawnDoubleAdvance,blackPawn,single,backSq,midSq]

theorem turn_after (g : Game) (a : Ply) : (g.play a).current.turn = g.current.turn.other := rfl

theorem across (g : Game) (a : Ply) :
    pos (g.play (mv a)).current = applyPly (pos g.current) a := by
  change pos (applyPly _ _) = _
  rw [←Mirror.next, mv_mv]

theorem legal_across (g : Game) (a : Ply) :
    IsLegalPly g.current (mv a) ↔ IsLegalPly (pos g.current) a := by
  rw [←Mirror.legal (m := mv a) (p := g.current),mv_mv]

theorem can_play (w : WinsFrom .black g) (l : IsLegalPly g.current m) :
    IsLegalAction g (.play m) := ⟨w.live (fun mate ↦ mate.2 ⟨m,l⟩),l⟩

theorem start (pair : Pair .black g h) (s : Setup f g.current)
    (leg : IsLegalPly h.current (one f)) : Pairing f g (h.play (one f)) := by
  have board : g.current.board = (pos h.current).board := pair.facing.1
  have rights : g.current.castlingRights = (pos h.current).castlingRights := pair.facing.2
  refine ⟨pair.left,pair.right.play (can_play pair.wins' leg),by
    simp only [Game.play,List.length_cons,pair.length],?_,pair.wins,
    pair.wins'.reply (by rw [pair.turn']; decide) leg⟩
  have aux : Setup f (pos h.current) := by rw [Setup,←board]; exact s
  obtain ⟨update,kept,target⟩ := shifted aux
  change Offset f g.current (pos (applyPly h.current (one f)))
  rw [←Mirror.next,flip_one]
  refine ⟨⟨s.1,s.2,?_,?_,?_,?_,rights.trans kept.symm⟩,.inl ⟨pair.turn,target⟩⟩
  · rw [update]; simp [backSq,midSq]
  · rw [update]; simp
  · intro x hb hm
    simp only [update,ite_eq_right hm,ite_eq_right hb,board]
  change g.current.turn = h.current.turn.other.other
  rw [Color.other_other,pair.turn,pair.turn']

theorem initial (won : Wins .black) (f : BoardIndex) :
    Pairing f .initial (Game.initial.play (one f)) :=
  start (Tandem.first won) ⟨rfl,rfl⟩ ((Opening.first_iff _).mpr (one_mem _))

theorem Pairing.alternate (pair : Pairing f g h) :
    g.current.turn = h.current.turn.other := pair.offset.turn

theorem Pairing.right_turn (pair : Pairing f g h) (t : g.current.turn = .black) :
    h.current.turn = .white := by
  have ht := congrArg Color.other pair.alternate
  rw [t,Color.other_other] at ht
  exact ht.symm

/-- No winning move on the unshifted side can close the gap by the
original double push. Both moves reset, even late in a long history. -/
theorem Pairing.no_double (pair : Pairing f g h) (t : g.current.turn = .black)
    (legal : IsLegalPly g.current (push f)) : ¬WinsFrom .black (g.play (push f)) := by
  intro w
  obtain ⟨other,same⟩ := pair.offset.toMarker.align legal
  have real := (legal_across h _).mpr other
  have yes := pair.win'.reply (by rw [pair.right_turn t]; decide) real
  have zero : (g.play (push f)).current.halfmoveClock = 0 :=
    clock_zero (.inl ⟨_,pair.offset.back,rfl⟩)
  have z : (h.play (mv (second f))).current.halfmoveClock = 0 := by
    rw [←Mirror.clock,across]
    exact clock_zero (.inl ⟨_,pair.offset.advanced,rfl⟩)
  have a := (wins_after_reset (pair.left.play (can_play pair.win legal)) zero).mp w
  have b := Mirror.reverse ((wins_after_reset (pair.right.play (can_play pair.win' real)) z).mp yes)
  rw [across] at b
  have turn : (applyPly (pos h.current) (second f)).turn = .white := by
    change (pos h.current).turn.other = _
    rw [←pair.offset.turn,t]; rfl
  exact a.exclusive (same.attack turn b)

theorem Pairing.meet (pair : Pairing f g h) (t : g.current.turn = .black)
    (legal : IsLegalPly g.current (single f)) (yes : WinsFrom .black (g.play (single f))) :
    Pair .black (g.play (single f)) h := by
  have rg := pair.left.play (can_play pair.win legal)
  have w : (g.play (single f)).current.turn = .white := by rw [turn_after,t]; rfl
  have u := pair.right_turn t
  obtain ⟨update,kept,_⟩ := shifted (p := g.current) (f := f) ⟨pair.offset.back,pair.offset.gap⟩
  have board : (g.play (single f)).current.board = (pos h.current).board := by
    change (applyPly g.current (single f)).board = _
    rw [update]
    funext x
    split_ifs with e k
    · rw [e]; exact pair.offset.advanced.symm
    · rw [k]; exact pair.offset.empty.symm
    exact pair.offset.agree x k e
  have safe := Royal.last_safe rg
  have safe' := Royal.last_safe pair.right
  rw [w] at safe
  rw [u] at safe'
  refine ⟨rg,pair.right,w,u,?_,?_,⟨board,kept.trans pair.offset.rights⟩,pair.long.symm,
    yes,pair.win'⟩
  · rw [board,Mirror.field]
    exact fun check ↦ safe' ((Mirror.inCheck (c := .black)).mp check)
  intro check
  rw [board,Mirror.field] at safe
  exact safe (Mirror.inCheck.mpr check)

end Chess.Shadow
