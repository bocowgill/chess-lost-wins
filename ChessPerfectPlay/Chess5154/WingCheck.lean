module

public import ChessPerfectPlay.Chess5154.WingMotion
public import ChessPerfectPlay.Chess5154.PawnClock

@[expose] public section

/-!
# Every edge switches the winner while preserving the same four-move win
-/

namespace Chess.Small.Wing.Run

def Fire (g : Game) : Prop :=
  Core g.current ∧ WinsFrom g.current.turn g ∧
    Script.run eight (attack g.current.turn) g.current (capture g.current.turn) = true

def check (goal : Cache → Bool) : Cache → List Op → Bool
  | s,[] => s.live && goal s
  | s,r :: rs => s.live && s.check r && check goal (s.next r) rs

variable {g u : Game} {s t : Cache} {rs : List Op} {goal : Cache → Bool}

theorem point (path : Reachable g) (armies : Full g) (inside : Core g.current)
    (low : (state g).live) : Point Fire g := by
  have active := History.still path.sequence (earlier low) inside.possible.1 inside.possible.2
  exact ⟨path,active,armies,inside,inside.wins path active,inside.plan⟩

theorem verified (path : Reachable g) (armies : Full g) (inside : Core g.current)
    (ok : check goal (state g) rs) :
    ∃ u, Chain Fire g rs.length u ∧ goal (state u) = true := by
  induction rs generalizing g with
  | nil =>
    obtain ⟨f,t⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨g,.done (point path armies inside f),t⟩
  | cons r rs ih =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨lo,step⟩,rest⟩ := ok
    have a := allowed step
    have now := point path armies inside lo
    have leg := a.legal inside
    have next := path.play (ply := r.ply) ⟨now.live,leg⟩
    have both : Full (g.play r.ply) :=
      fun c ↦ (Roster.untouched c leg a.free).trans (armies c)
    rw [←a.compute] at rest
    obtain ⟨u,chain,last⟩ := ih next both (a.preserves inside) rest
    exact ⟨u,.move now leg chain,last⟩

def From (s : Cache) (n : ℕ) (goal : Cache → Bool) : Prop :=
  ∀ g, Reachable g → Full g → Core g.current → state g = s →
    ∃ u, Chain Fire g n u ∧ goal (state u) = true

def endAt (t : Cache) (s : Cache) : Bool := decide (s = t)

theorem block {n : ℕ} (len : rs.length = n) (ok : check goal s rs) :
    From s n goal := by
  rintro g path armies inside rfl
  exact len ▸ verified path armies inside ok

theorem From.add {n k : ℕ} (a : From s n (endAt t)) (b : From t k goal) :
    From s (n+k) goal := by
  intro g r h w eq
  obtain ⟨u,first,ok⟩ := a g r h w eq
  have l := first.last
  obtain ⟨v,second,done⟩ := b u l.path l.full l.test.1 (of_decide_eq_true ok)
  exact ⟨v,first.append second,done⟩

/-- The same certificates are available on both sides of every error. -/
theorem switch {m : Ply} {n : ℕ} (p : Point Fire g) (tail : Chain Fire (g.play m) n u) :
    WinsFrom g.current.turn g ∧ WinsFrom g.current.turn.other (g.play m) :=
  ⟨p.test.2.1, tail.first.test.2.1⟩

end Chess.Small.Wing.Run
