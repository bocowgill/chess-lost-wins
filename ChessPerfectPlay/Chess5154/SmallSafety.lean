module

public import ChessPerfectPlay.Chess5154.SmallBoard

@[expose] public section

/-!
# Mate avoidance on any of the rectangles

A legal policy chooses a move on every one of its turns with a
legal move. The opponent may play any legal sequence. Excluding
checkmate on all finite prefixes suffices for safety when infinite
play draws. Any earlier termination by a draw also preserves safety.
-/

namespace Chess.Small

variable {r : Rules} {p q : Position} {d : Color} {I : Position → Prop}

def HasMove (r : Rules) (p : Position) := ∃ m, r.legal p m

def Mated (r : Rules) (p : Position) := InCheck p.board p.turn ∧ ¬HasMove r p

def PolicyOK (r : Rules) (d : Color) (f : Position → Ply) :=
  ∀ p, p.turn = d → HasMove r p → r.legal p (f p)

def Next (r : Rules) (d : Color) (f : Position → Ply) (p q : Position) :=
  ∃ m, r.legal p m ∧ (p.turn = d → m = f p) ∧ applyPly p m = q

def Holds (r : Rules) (d : Color) (p : Position) :=
  ∃ f, PolicyOK r d f ∧ ∀ q, Relation.ReflTransGen (Next r d f) p q →
    q.turn = d → ¬Mated r q

def Draw (r : Rules) (p : Position) := Holds r .white p ∧ Holds r .black p

structure Lock (r : Rules) (d : Color) (I : Position → Prop) : Prop where
  safe : ∀ {p}, I p → p.turn = d → ¬Mated r p
  stay : ∀ {p}, I p → p.turn = d → HasMove r p →
    ∃ m, r.legal p m ∧ I (applyPly p m)
  all : ∀ {p m}, I p → p.turn ≠ d → r.legal p m → I (applyPly p m)

theorem Lock.standard (h : Lock orthodox d I) : Sanctuary d I :=
  ⟨h.safe,h.stay,h.all⟩

theorem Lock.uniform (h : Lock r d I) :
    ∃ f, PolicyOK r d f ∧ ∀ p, I p →
      ∀ q, Relation.ReflTransGen (Next r d f) p q → q.turn = d → ¬Mated r q := by
  classical
  have candidates (p : Position) :
      ∃ m, p.turn = d → HasMove r p → r.legal p m ∧ (I p → I (applyPly p m)) := by
    by_cases live : p.turn = d ∧ HasMove r p
    · by_cases inner : I p
      · obtain ⟨m,leg,go⟩ := h.stay inner live.1 live.2
        exact ⟨m,fun _ _ ↦ ⟨leg,fun _ ↦ go⟩⟩
      obtain ⟨m,leg⟩ := live.2
      exact ⟨m,fun _ _ ↦ ⟨leg,fun a ↦ (inner a).elim⟩⟩
    exact ⟨⟨kingHome d,kingHome d,none⟩,fun a b ↦ (live ⟨a,b⟩).elim⟩
  choose f moves using candidates
  refine ⟨f,fun p t h ↦ (moves p t h).1,?_⟩
  intro p start q path turn
  apply h.safe _ turn
  clear turn
  induction path with
  | refl => exact start
  | @tail x y _ step ih =>
    obtain ⟨m,leg,choice,rfl⟩ := step
    by_cases own : x.turn = d
    · rw [choice own]
      exact (moves x own ⟨m,leg⟩).2 ih
    exact h.all ih own leg

theorem Lock.holds (h : Lock r d I) (start : I p) : Holds r d p := by
  obtain ⟨f,ok,guarantee⟩ := h.uniform
  exact ⟨f,ok,guarantee p start⟩

/-- Legal reachability, with no prescribed choices by either player. -/
def Path (r : Rules) :=
  Relation.ReflTransGen fun p q ↦ ∃ m, r.legal p m ∧ applyPly p m = q

/-- Ordinary board effect even on a raw position carrying irrelevant flags. -/
theorem normal {b : Bool} {a : Rect} {m : Ply} (h : Legal a b p m) :
    ∃ v, p.board m.src = some v ∧
      applyBoard p m = fun s ↦ if s = m.dst then some (movedPiece v m)
        else if s = m.src then none else p.board s := by
  obtain ⟨_,_,⟨v,on,col,_,_,_,mo⟩,_⟩ := h
  have castle : castleSide? v m = none := by
    by_cases king : v.kind = .king
    · have near : fileDistance m.src m.dst ≤ 1 := by
        simp [Motion,PieceAttacks,king] at mo
        exact mo.2.1
      have miss (s : CastleSide) :
          ¬(m.src = kingHome v.color ∧ m.dst = castleKingDestination v.color s) := by
        rintro ⟨x,y⟩
        rw [x,y] at near
        have far : ∀ c s, ¬fileDistance (kingHome c) (castleKingDestination c s) ≤ 1 := by
          intro c side
          cases c <;> cases side <;> decide
        exact far _ _ near
      simp only [castleSide?,king,ne_eq,not_true_eq_false,ite_false,miss]
    simp [castleSide?,king]
  have no : ¬IsEnPassant p v m := by
    intro ep
    rw [Motion,ite_eq_left ep.1] at mo
    rcases mo with step|⟨_,_,occ,_⟩
    · have bad := ep.2.1.1
      simp [fileDistance,step.1] at bad
    rw [ep.2.2.2.1] at occ
    cases occ
  exact ⟨v,on,by simp [applyBoard,on,castle,no]⟩

end Chess.Small
