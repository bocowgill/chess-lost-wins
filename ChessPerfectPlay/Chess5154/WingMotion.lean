module

public import ChessPerfectPlay.Chess5154.WingRegisters
public import ChessPerfectPlay.Chess5154.WingCore

@[expose] public section

/-!
# Sound projection for the reserve pawns and knights
-/

namespace Chess.Small.Wing.Run

open Bits

/-- A single pawn push or a noncapturing knight move. -/
structure Op where
  x : Square
  y : Square
  pawn : Bool

def Op.ply (r : Op) : Ply := ⟨r.x,r.y,none⟩
def Op.kind (r : Op) := if r.pawn then PieceKind.pawn else .knight
def Op.pc (r : Op) (d : Color) : Piece := ⟨d,r.kind⟩

def Op.room (r : Op) (d : Color) : Prop :=
  ¬In r.x ∧ ¬In r.y ∧
  (if r.pawn then
    r.x.file = r.y.file ∧
    (if d = .white then r.x.rank.val + 1 = r.y.rank.val ∧ r.y.rank ≠ 7
     else r.y.rank.val + 1 = r.x.rank.val ∧ r.y.rank ≠ 0)
  else 5 ≤ r.y.file.val ∧
    ((fileDistance r.x r.y = 1 ∧ rankDistance r.x r.y = 2) ∨
     (fileDistance r.x r.y = 2 ∧ rankDistance r.x r.y = 1)))

instance (r : Op) (d : Color) : Decidable (r.room d) := by unfold Op.room; infer_instance

def Cache.check (s : Cache) (r : Op) :=
  let source := if r.pawn then (if s.pair.turn = .white then s.wp else s.bp)
                else (if s.pair.turn = .white then s.pair.w else s.pair.b)
  has source r.x && !(has s.busy r.y) && decide (r.room s.pair.turn)

def Op.revise (r : Op) (d : Color) (f : Query) (a : ℕ) : ℕ :=
  put (put a r.x false) r.y (f (some (r.pc d)))

def Cache.next (s : Cache) (r : Op) : Cache :=
  let f := r.revise s.pair.turn
  ⟨⟨f (on .white .knight) s.pair.w, f (on .black .knight) s.pair.b, s.pair.turn.other⟩,
    f occupied s.busy, f (on .white .pawn) s.wp, f (on .black .pawn) s.bp,
    if r.pawn then 0 else s.clock + 1, if r.pawn then [] else s.pair :: s.old⟩

structure Allowed (p : Position) (r : Op) : Prop where
  src : p.board r.x = some (r.pc p.turn)
  dst : p.board r.y = none
  room : r.room p.turn

variable {p : Position} {g : Game} {r : Op}

theorem allowed (ok : (state g).check r) : Allowed g.current r := by
  simp only [Cache.check,state,key,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨src,dst⟩,room⟩ := ok
  refine ⟨?_,?_,of_decide_eq_true room⟩
  · cases d : g.current.turn <;> cases t : r.pawn <;>
      simpa [Op.pc,Op.kind,d,t,build,on] using src
  · simpa [occupied,build] using dst

theorem Allowed.ne (ok : Allowed p r) : r.x ≠ r.y := by
  intro eq
  have := ok.src
  rw [eq,ok.dst] at this
  contradiction

theorem Allowed.off (ok : Allowed p r) : ¬IsEnPassant p (r.pc p.turn) r.ply := by
  intro bad
  have room := ok.room
  have pawn := bad.1
  have step := bad.2.1.1
  cases e : r.pawn
  · simp [Op.pc,Op.kind,e] at pawn
  · simp only [Op.room,e,ite_true] at room
    simp [fileDistance,Op.ply,room.2.2.1] at step

theorem Allowed.free (ok : Allowed p r) : ¬IsCapture p r.ply := by
  unfold IsCapture
  change ¬(p.board r.y ≠ none ∨ ∃ v, p.board r.x = some v ∧ IsEnPassant p v r.ply)
  simp only [ok.src,ok.dst,Option.some.injEq,exists_eq_left',ok.off]
  simp

theorem Allowed.update (ok : Allowed p r) :
    applyBoard p r.ply =
      fun s ↦ if s = r.y then some (r.pc p.turn) else if s = r.x then none else p.board s := by
  have no : castleSide? (r.pc p.turn) r.ply = none := by
    cases h : r.pawn <;> simp [Op.pc,Op.kind,h,castleSide?]
  have src : p.board r.ply.src = some (r.pc p.turn) := ok.src
  funext s
  simp only [applyBoard,src,no,ok.off,false_and,ite_false]
  rfl

theorem Allowed.pseudo (ok : Allowed p r) : IsPseudoLegal p r.ply := by
  refine ⟨_,ok.src,rfl,ok.ne,?_,?_⟩
  · simp [DestinationAllowed,Op.ply,ok.dst]
  have room := ok.room.2.2
  cases e : r.pawn
  · simp only [e,Bool.false_eq_true,ite_false] at room
    exact ⟨by simp [ValidPromotion,Op.pc,Op.kind,e,Op.ply],by
      simpa [PieceMovement,Op.pc,Op.kind,e,Op.ply] using room.2⟩
  · simp only [e,ite_true] at room
    constructor
    · cases h : p.turn <;> simp [h] at room <;>
        simp [ValidPromotion,Op.pc,Op.kind,e,Op.ply,room.2.2]
    · simp only [PieceMovement,Op.pc,Op.kind,e,ite_true]
      left
      refine ⟨room.1,ok.dst,?_⟩
      cases h : p.turn <;> simp [h] at room <;> exact room.2.1

theorem Allowed.preserves (ok : Allowed p r) (inside : Core p) :
    Core (applyPly p r.ply) := by
  have good : Minor r.y (r.pc p.turn) := by
    have shape := ok.room.2.2
    cases u : r.pawn
    · simp [u] at shape
      exact .inr ⟨by simp [Op.pc,Op.kind,u],shape.1⟩
    exact .inl (by simp [Op.pc,Op.kind,u])
  have out := ok.room
  refine ⟨?_,?_,?_⟩
  · intro s i
    change applyBoard p r.ply s = _
    have ex : s ≠ r.x := fun e ↦ out.1 (e ▸ i)
    have ey : s ≠ r.y := fun e ↦ out.2.1 (e ▸ i)
    simp [ok.update,ex,ey,inside.same s i]
  · intro s z v h
    change applyBoard p r.ply s = _ at h
    simp only [ok.update] at h
    split_ifs at h with dy sx
    · subst s
      cases h
      exact good
    · exact inside.reserve s z v h
  · intro s i
    have src : p.board r.ply.src = some (r.pc p.turn) := ok.src
    have f : s.file ≠ r.ply.src.file := by
      intro e
      exact out.1 (by unfold In; rw [show r.x.file = s.file from e.symm]; exact i)
    simp only [applyPly,nextEnPassantTarget,src]
    split <;> cases p.turn <;> rintro z <;>
      first | contradiction | (have q := congrArg Square.file (Option.some.inj z.symm); exact f q)


theorem safe (inside : Core p) (d : Color) : ¬InCheck p.board d := by
  have deep (c : Color) :
      (Exec.squares.all fun k ↦ decide (fixed k = some ⟨c,.king⟩ → Deep k)) = true := by
    cases c <;> decide +kernel
  have facts := deep d
  simp only [List.all_eq_true,Exec.mem_squares,true_implies,decide_eq_true_eq] at facts
  have clear : Exec.inCheck fixed d = false := by cases d <;> decide +kernel
  exact inside.cover.safe facts fun hit ↦ Bool.noConfusion (clear.symm.trans
    ((Exec.inCheck_iff _ _).mpr hit))

theorem Allowed.legal (ok : Allowed p r) (inside : Core p) : IsLegalPly p r.ply :=
  ⟨ok.pseudo,safe (ok.preserves inside) p.turn⟩

theorem Allowed.board (ok : Allowed p r) (f : Query) (empty : f none = false) :
    build (applyBoard p r.ply) f = r.revise p.turn f (build p.board f) := by
  rw [ok.update,bit_write,bit_write,empty]
  rfl

theorem Allowed.time (ok : Allowed p r) :
    (applyPly p r.ply).halfmoveClock = if r.pawn then 0 else p.halfmoveClock+1 := by
  cases u : r.pawn
  · apply clock_succ
    have src : p.board r.ply.src = some (r.pc p.turn) := ok.src
    simp [Resets,ok.free,src,Op.pc,Op.kind,u]
  · exact clock_zero (.inl ⟨_,ok.src,by simp [Op.pc,Op.kind,u]⟩)

theorem Allowed.keys (ok : Allowed g.current r) :
    Run.keys (g.play r.ply) = if r.pawn then [] else key g.current :: Run.keys g := by
  simp only [Run.keys,Game.play,ok.time]
  cases r.pawn <;> simp

theorem Allowed.compute (ok : Allowed g.current r) :
    state (g.play r.ply) = (state g).next r := by
  have pos : (g.play r.ply).current = applyPly g.current r.ply := rfl
  have bd : (applyPly g.current r.ply).board = applyBoard g.current r.ply := rfl
  have turn : (applyPly g.current r.ply).turn = g.current.turn.other := rfl
  simp only [state,Cache.next,key,ok.keys,pos,bd,turn,ok.time,
    ok.board (on .white .knight) rfl,ok.board (on .black .knight) rfl,ok.board occupied rfl,
    ok.board (on .white .pawn) rfl,ok.board (on .black .pawn) rfl]

end Chess.Small.Wing.Run
