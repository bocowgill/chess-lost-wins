module

public import ChessPerfectPlay.Chess5154.RelayOpening
public import ChessPerfectPlay.Chess5154.SameHalf
public import ChessPerfectPlay.Chess5154.Exchange

@[expose] public section

/-!
# The no-contact part of a relay

Each real game retains both full armies. On two adjacent boards the
Black half on the first agrees with White on the second, including
the two relevant castling rights. The other armies can differ.
-/

namespace Chess.Relay

open Median Tandem

structure Field (p : Position) : Prop where
  turn : p.turn = .white
  separated : Separated p.board
  pawns : Files p.board
  opposing : Files (Mirror.pos p).board

structure Clean (g : Game) : Prop where
  full : Pristine g
  field : Field g.current

variable {p : Position} {g h : Game} {n : ℕ} {m a b c : Ply}

theorem Field.initial : Field initialPosition := by
  have init := Base.initial
  exact ⟨rfl,init.mirror.side,init.pawns,by rw [Mirror.start]; exact init.pawns⟩

theorem Field.rotate (field : Field p) (leg : IsLegalPly p m) (low : Low m.dst) :
    Field (rotated p m) := by
  obtain ⟨_,i,shape⟩ := interior field.turn field.separated leg.1 low
  refine ⟨(Color.other_other _).trans field.turn,(i.side field.separated).flip,
    (aligned i).symm.files field.opposing,?_⟩
  rw [rotated,Mirror.pos_pos]
  exact i.files shape field.pawns

theorem link_turn (p : Position) (a b : Ply) :
    rotated (rotated p a) b = applyPly (applyPly p a) (Mirror.mv b) := by
  unfold rotated
  rw [←Mirror.next,Mirror.pos_pos]

theorem return_position (g : Game) (a b : Ply) :
    (next g a b).current = rotated (rotated g.current a) b :=
  (link_turn _ _ _).symm

theorem flipped (t : Answers g a b) : IsLegalPly (rotated g.current a) b := by
  have e := Mirror.legal.mpr t.1.2
  rw [Mirror.mv_mv] at e
  exact e

theorem reflect_capture : IsCapture (Mirror.pos p) (Mirror.mv m) ↔ IsCapture p m := by
  simp only [IsCapture,Mirror.field,Mirror.src,Mirror.dst,Mirror.view]
  cases p.board m.src <;> simp

theorem Clean.advance (ok : Clean g) (atG : BoardAt home n g) (ab : Pass home g a b) :
    Clean (next g a b) := by
  have mid := ok.field.rotate ab.input.1 ab.input.2
  have fin := mid.rotate (flipped ab.won) ab.allowed
  obtain ⟨_,i,_⟩ := interior ok.field.turn ok.field.separated ab.input.1.1 ab.input.2
  obtain ⟨_,j,_⟩ := interior mid.turn mid.separated (flipped ab.won).1 ab.allowed
  obtain ⟨act,reply⟩ := atG.actions ab.won
  refine ⟨(ok.full.play act i.no_capture i.plain).play reply ?_ j.plain,by
    rw [return_position]; exact fin⟩
  intro cap
  have hit := reflect_capture.mpr cap
  rw [Mirror.mv_mv] at hit
  exact j.no_capture hit

theorem carry (before : Alike (Mirror.pos g.current) h.current)
    (left : Field g.current) (right : Field h.current)
    (l : Pass home g a b) (r : Pass home h b c) :
    Alike (Mirror.pos (next g a b).current) (next h b c).current := by
  obtain ⟨_,i,_⟩ := interior left.turn left.separated l.input.1.1 l.input.2
  have mid := left.rotate l.input.1 l.input.2
  obtain ⟨_,j,_⟩ := interior mid.turn mid.separated (flipped l.won).1 l.allowed
  have matchP := (aligned i).trans before
  have after := matchP.update j (matchP.copy right.separated j)
  have late := right.rotate r.input.1 r.input.2
  obtain ⟨_,k,_⟩ := interior late.turn late.separated (flipped r.won).1 r.allowed
  have far := aligned k
  rw [show Mirror.pos (rotated h.current b) = applyPly h.current b by
    rw [rotated,Mirror.pos_pos]] at far
  rw [return_position,return_position,rotated,Mirror.pos_pos]
  exact after.trans far.symm

theorem Edge.aligned (e : Edge home n g h) :
    Clean g ∧ Clean h ∧ Alike (Mirror.pos g.current) h.current := by
  induction e with
  | start =>
    have ok : Clean .initial := ⟨.initial,Field.initial⟩
    exact ⟨ok,ok,by change Alike (Mirror.pos initialPosition) _
                    rw [Mirror.start]
                    exact ⟨fun _ _ ↦ rfl,fun _ ↦ rfl⟩⟩
  | step edge l r ih =>
    obtain ⟨u,v,eq⟩ := ih
    exact ⟨u.advance edge.positions.1 l,v.advance edge.positions.2 r,
      carry eq u.field v.field l r⟩

end Chess.Relay
