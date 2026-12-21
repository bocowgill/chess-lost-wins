module

public import ChessPerfectPlay.Chess5154.KnightTempo
public import ChessPerfectPlay.Chess5154.RelayLine

@[expose] public section

/-!
# Comparing initiative with either side to move

Both real games have the same player to move and that player is
winning in each. Normalize each mover to White for the geometric
lemmas, including castling. Actual histories, sides and repetition
rights are kept on both boards.
-/

namespace Chess.Initiative

open Mirror Median Relay

def orient : Color → Position → Position
  | .white => id
  | .black => pos

def send : Color → Ply → Ply
  | .white => id
  | .black => mv

variable {c : Color} {g h : Game} {a b : Ply} {p q : Position}

theorem turn (t : p.turn = c) : (orient c p).turn = .white := by
  cases c <;> simp [orient,pos,t,Color.other]

@[simp] theorem twice (c : Color) (a : Ply) : send c (send c a) = a := by
  cases c <;> simp [send]

theorem other (c : Color) (a : Ply) : send c.other (mv a) = send c a := by
  cases c <;> simp [send,Color.other]

theorem legal : IsLegalPly p (send c a) ↔ IsLegalPly (orient c p) a := by
  cases c with
  | white => rfl
  | black => exact (Mirror.legal (m := mv a) (p := p)).symm.trans (by rw [mv_mv]; rfl)

theorem after (c : Color) (p : Position) (a : Ply) :
    orient c.other (applyPly p (send c a)) = rotated (orient c p) a := by
  cases c
  · rfl
  change applyPly p (mv a) = pos (applyPly (pos p) a)
  rw [←Mirror.next,pos_pos]

theorem capture : IsCapture (orient c p) a ↔ IsCapture p (send c a) := by
  cases c with
  | white => rfl
  | black => exact (by
      have eq := reflect_capture (p := p) (m := mv a)
      rw [mv_mv] at eq
      exact eq)

theorem plain (c : Color) (a : Ply) : (send c a).promotion = a.promotion := by
  cases c <;> rfl

structure Army (c : Color) (g : Game) : Prop where
  full : Pristine g
  onMove : g.current.turn = c
  field : Field (orient c g.current)

structure Attack (c : Color) (g : Game) : Prop extends Army c g where
  win : WinsFrom c g

/-- A normalized move retaining the full win in the actual history. -/
def Choice (c : Color) (g : Game) (a : Ply) :=
  IsLegalAction g (.play (send c a)) ∧ WinsFrom c (g.play (send c a))

def Home (c : Color) (g : Game) (a : Ply) :=
  IsLegalPly (orient c g.current) a ∧ Low a.dst

theorem Attack.choose (w : Attack c g) : ∃ a, Choice c g a := by
  obtain ⟨a,leg,won⟩ := w.win.choose w.onMove
  exact ⟨send c a,by rw [Choice,twice]; exact ⟨leg,won⟩⟩

theorem Attack.live (w : Attack c g) : Live g :=
  w.choose.choose_spec.1.live

theorem Army.advance (s : Army c g) (alive : Live g) (hm : Home c g a) :
    Army c.other (g.play (send c a)) := by
  obtain ⟨_,i,_⟩ := interior s.field.turn s.field.separated hm.1.1 hm.2
  refine ⟨s.full.play ⟨alive,legal.mpr hm.1⟩ (mt capture.mpr i.no_capture)
    ((plain ..).trans i.plain),congrArg Color.other s.onMove,?_⟩
  change Field (orient c.other (applyPly g.current (send c a)))
  rw [after]
  exact s.field.rotate hm.1 hm.2

/-- Agreement of one army with its reflected copy, restricted to its
half and its own rights. -/
def Between (p q : Position) := Alike (pos p) q ∧ Alike (pos q) p

theorem Between.full (z : Between p q) :
    p.board = board q.board ∧ p.castlingRights = rights q.castlingRights := by
  constructor
  · funext x
    by_cases low : Low x
    · exact (z.2.pieces x low).symm
    have h := z.1.pieces (sq x) (low_flip.mpr low)
    exact (congrFun (board_board p.board).symm x).trans (congrArg (Option.map pc) h)
  obtain ⟨b,r⟩ := z
  obtain ⟨_,rs⟩ := b
  have e := r.rights
  have a := e .kingside
  have b := e .queenside
  have f := rs .kingside
  have d := rs .queenside
  cases h : p.castlingRights
  cases k : q.castlingRights
  simp only [castling,h,k,rights,CastlingRights.has] at a b f d ⊢
  simp [a,b,f,d]

theorem Between.of_full (b : p.board = board q.board)
    (r : p.castlingRights = rights q.castlingRights) : Between p q := by
  constructor
  · exact ⟨fun _ _ ↦ by rw [field,b,board_board],
      fun _ ↦ by rw [castling,r,rights_rights]⟩
  exact ⟨fun _ _ ↦ by rw [field,b],fun _ ↦ by rw [castling,r]⟩

theorem Between.flip (z : Between p q) : Between q p := And.symm z

structure Contest (c : Color) (g h : Game) : Prop where
  left : Attack c g
  right : Attack c h
  matchUp : Between (orient c g.current) (orient c h.current)

theorem Contest.flip (s : Contest c g h) : Contest c h g :=
  ⟨s.right,s.left,s.matchUp.flip⟩

theorem Contest.facing (s : Contest c g h) : Tandem.Facing g h := by
  have both := s.matchUp.full
  cases c
  · exact both
  simp only [orient,field,castling,board_board,rights_rights] at both
  exact ⟨by simpa only [board_board] using congrArg board both.1,
    by simpa only [rights_rights] using congrArg rights both.2⟩

end Chess.Initiative
