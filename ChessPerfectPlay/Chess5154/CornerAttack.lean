module

public import ChessPerfectPlay.Chess5154.SmallScript
public import ChessPerfectPlay.Chess5154.Timing

@[expose] public section

/-!
# The corner threat after 4.fxe4

In the authors' White oracle the point is the threat of Qf3+.
Here a single two-move instruction covers every defense except
the countercheck Qf5+. Its response is checked separately.
-/

namespace Chess.Small

namespace Script

variable {r : Rules} {p : Position} {c : Color} {e : Generator r}
  {s : Script} {exception : Ply}

def except (e : Generator r) (p : Position) (s : Script) (exception : Ply) :=
  (e.list p).all fun m ↦ m == exception || run e s (Exec.play p m) m

theorem remaining (ok : except e p s exception) (turn : p.turn ≠ c)
    {m : Ply} (leg : r.legal p m) (diff : m ≠ exception) :
    MateBy r c s.height (applyPly p m) := by
  simp only [except,List.all_eq_true,e.complete,Bool.or_eq_true,beq_iff_eq,
    Exec.play_eq] at ok
  exact sound (Color.other_of_ne turn) ((ok m leg).resolve_left diff)

end Script

namespace CornerAttack

open Line

def line : List Ply := [
  move 1 2 1 3, move 2 4 1 3, move 2 2 1 3, move 3 4 3 3, move 4 2 4 3,
  move 5 4 4 3, move 5 2 4 3]

def target := replay start line

def exceptional := move 4 5 5 4
def take := move 4 3 5 4
def counter := Exec.play target exceptional
def fork := Exec.play counter take

def cross : Script := .play (move 4 1 5 2) (.play (move 5 2 5 4) .stop)

set_option maxRecDepth 35000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem reachable : Path gardner start target :=
  path (r := gardner.rect) (b := true) (p := start) (xs := line) (by decide +kernel)

theorem data : target.turn = .black ∧ (five.list target).length = 7 ∧
    five.ok target exceptional = true ∧ five.ok counter take = true ∧
    Exec.inCheck counter.board .white = true ∧ Script.except five target cross exceptional = true :=
  by decide +kernel

theorem six {m : Ply} (ok : gardner.legal target m) (different : m ≠ exceptional) :
    MateBy gardner .white 2 (applyPly target m) :=
  Script.remaining data.2.2.2.2.2 (by rw [data.1]; decide) ok different

theorem forced {n : ℕ} (spare : 1 ≤ n) (win : MateBy gardner .white n fork) :
    MateBy gardner .white (n+1) target := by
  have defends := (five.correct ..).mp data.2.2.1
  have replies := (five.correct ..).mp data.2.2.2.1
  refine .resist (by rw [data.1]; decide) ⟨_,defends⟩ ?_
  intro m ok
  by_cases diff : m = exceptional
  · subst m
    rw [←Exec.play_eq]
    refine .strike (m := take) (by decide +kernel) replies ?_
    rw [←Exec.play_eq]
    exact win
  exact (six ok diff).longer (by omega)

end CornerAttack
end Chess.Small
