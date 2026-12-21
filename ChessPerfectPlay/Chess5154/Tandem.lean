module

public import ChessPerfectPlay.Chess5154.WinningMove
public import ChessPerfectPlay.Chess5154.Pass

@[expose] public section

/-!
# Move pairs played in opposite orders

Both halves are real games starting with White. Reflect the right
board to compare them. No player ever passes. The clocks, targets and
histories are allowed to differ and are always evaluated separately.
-/

namespace Chess.Tandem

open Mirror Exec

def Facing (g h : Game) : Prop := g.current.board = board h.current.board ∧
  g.current.castlingRights = rights h.current.castlingRights

noncomputable def next (g : Game) (a b : Ply) : Game := (g.play a).play (mv b)

def Order (g : Game) (a b : Ply) : Prop :=
  IsLegalPly g.current a ∧ IsLegalPly (g.play a).current (mv b)

def SquarePair (g h : Game) (a b : Ply) : Prop :=
  Order g a b ∧ Order h b a ∧ Facing (next g a b) (next h b a)

def Eligible (g : Game) (a : Ply) : Prop :=
  IsLegalPly g.current a ∧ WinsFrom .white (g.play a)

def Answers (g : Game) (a b : Ply) : Prop :=
  Order g a b ∧ WinsFrom .black (next g a b)

/-- For White, both first moves must preserve the advantage.
For Black, both second moves must preserve the advantage. -/
def Continues (c : Color) (g h : Game) (a b : Ply) : Prop :=
  SquarePair g h a b ∧ match c with
    | .white => Eligible g a ∧ Eligible h b
    | .black => Answers g a b ∧ Answers h b a

structure Pair (c : Color) (g h : Game) : Prop where
  left : Reachable g
  right : Reachable h
  turn : g.current.turn = .white
  turn' : h.current.turn = .white
  clear : ¬InCheck g.current.board .white
  clear' : ¬InCheck h.current.board .white
  facing : Facing g h
  length : g.previous.length = h.previous.length
  wins : WinsFrom c g
  wins' : WinsFrom c h

variable {g h : Game} {a b : Ply} {c : Color}

theorem Facing.flip (z : Facing g h) : Facing h g := by
  simp [Facing,z.1,z.2]

theorem SquarePair.flip (p : SquarePair g h a b) : SquarePair h g b a :=
  ⟨p.2.1,p.1,p.2.2.flip⟩

theorem Pair.flip (p : Pair c g h) : Pair c h g :=
  ⟨p.right,p.left,p.turn',p.turn,p.clear',p.clear,p.facing.flip,p.length.symm,p.wins',p.wins⟩

theorem Continues.flip (z : Continues c g h a b) : Continues c h g b a := by
  cases c <;> exact ⟨z.1.flip,z.2.2,z.2.1⟩

theorem first (win : Wins c) : Pair c .initial .initial := by
  have clear : ¬InCheck initialPosition.board .white := by
    rw [←inCheck_iff]
    decide +kernel
  exact ⟨.initial,.initial,rfl,rfl,clear,clear,
    ⟨(congrArg Position.board start).symm,rfl⟩,rfl,
    WinsFrom.initial.mpr win,WinsFrom.initial.mpr win⟩

theorem opening {a b : Ply} (ha : a ∈ Opening.white) (hb : b ∈ Opening.white) :
    SquarePair .initial .initial a b := by
  refine ⟨⟨(Opening.first_iff a).mpr ha,(Opening.reply_iff ha _).mpr (Tempo.reflect hb)⟩,
    ⟨(Opening.first_iff b).mpr hb,(Opening.reply_iff hb _).mpr (Tempo.reflect ha)⟩,?_⟩
  have eq := Tempo.flipped ha (Tempo.reflect hb)
  unfold Tempo.opposite Opening.pair at eq
  simp only [mv_mv,play_eq] at eq
  exact ⟨eq.board,eq.rights⟩

theorem Pair.live (p : Pair c g h) : Live g :=
  p.wins.live fun m ↦ p.clear (by rw [←p.turn]; exact m.1)

theorem Pair.turnAfter (p : Pair c g h) (a : Ply) :
    (g.play a).current.turn = .black := congrArg Color.other p.turn

theorem Pair.turnNext (p : Pair c g h) (a b : Ply) :
    (next g a b).current.turn = .white := congrArg Color.other (p.turnAfter a)

theorem Pair.clearNext (p : Pair c g h) (q : SquarePair g h a b) :
    ¬InCheck (next g a b).current.board .white := by
  have no := q.2.1.2.2
  rw [p.flip.turnAfter] at no
  rw [q.2.2.1]
  exact fun e ↦ no ((Mirror.inCheck (c := .black)).mp e)

theorem Pair.half (p : Pair c g h) (ok : Continues c g h a b) :
    Reachable (next g a b) ∧ WinsFrom c (next g a b) := by
  have played := p.left.play (ply := a) ⟨p.live,ok.1.1.1⟩
  have middle : WinsFrom c (g.play a) := by
    cases c
    · exact ok.2.1.2
    exact p.wins.reply (by rw [p.turn]; decide) ok.1.1.1
  have live := middle.live (fun hm ↦ hm.2 ⟨_,ok.1.1.2⟩)
  refine ⟨played.play ⟨live,ok.1.1.2⟩,?_⟩
  cases c
  · exact middle.reply (by rw [p.turnAfter]; decide) ok.1.1.2
  exact ok.2.1.2

theorem Pair.extend (p : Pair c g h) (ok : Continues c g h a b) :
    Pair c (next g a b) (next h b a) := by
  obtain ⟨r,w⟩ := p.half ok
  obtain ⟨s,u⟩ := p.flip.half ok.flip
  exact ⟨r,s,p.turnNext _ _,p.flip.turnNext _ _,p.clearNext ok.1,p.flip.clearNext ok.1.flip,
    ok.1.2.2,congrArg (· + 2) p.length,w,u⟩

theorem Pair.attack (p : Pair .white g h) : ∃ a, Eligible g a :=
  let ⟨a,leg,win⟩ := p.wins.choose p.turn
  ⟨a,leg.2,win⟩

theorem Pair.respond (p : Pair .black g h) (ha : IsLegalPly g.current a) :
    ∃ b, Answers g a b := by
  obtain ⟨m,leg,win⟩ := (p.wins.reply (by rw [p.turn]; decide) ha).choose (p.turnAfter a)
  refine ⟨mv m,⟨ha,?_⟩,?_⟩
  · rw [mv_mv]; exact leg.2
  rw [next,mv_mv]; exact win

end Chess.Tandem
