module

public import ChessPerfectPlay.Chess5154.SmallMate

@[expose] public section

/-!
# A short conditional plan for attacking play

Use one move across as many opponent choices as possible, with
exceptions selected by the previous opposing move. A plan can
stop only after checkmate. The universal test comes from a
separately verified move generator for the chosen rules.
-/

namespace Chess.Small

structure Generator (r : Rules) where
  list : Position → List Ply
  ok : Position → Ply → Bool
  complete : ∀ p m, m ∈ list p ↔ r.legal p m
  correct : ∀ p m, ok p m = true ↔ r.legal p m

def five : Generator gardner := ⟨moves gardner.rect true,legal gardner.rect true,
  mem_moves gardner.rect true,legal_iff gardner.rect true⟩

def eight : Generator orthodox :=
  ⟨Exec.moves,Exec.legal,Exec.mem_moves,Exec.legal_iff⟩

inductive Script
  | stop
  | play (m : Ply) (tail : Script)
  | ifWas (last : Ply) (yes no : Script)
  | landed (x : Square) (yes no : Script)

namespace Script

def height : Script → ℕ
  | .stop => 0
  | .play _ tail => height tail + 1
  | .ifWas _ a b | .landed _ a b => max (height a) (height b)

variable {r : Rules} {p : Position} {m : Ply} {e : Generator r} {c : Color}

def against (e : Generator r) (p : Position) (next : Position → Ply → Bool) :=
  let replies := e.list p
  (Exec.inCheck p.board p.turn || !replies.isEmpty) &&
    replies.all (fun m ↦ next (Exec.play p m) m)

def run (e : Generator r) : Script → Position → Ply → Bool
  | .stop,_,_ => false
  | .play m rest,p,_ => e.ok p m && against e (Exec.play p m) (run e rest)
  | .ifWas x a b,p,z => if z = x then run e a p z else run e b p z
  | .landed x a b,p,z => if z.dst = x then run e a p z else run e b p z

def test (e : Generator r) (s : Script) (p : Position) := against e p (run e s)

theorem audit {t : Position → Ply → Bool} {n : ℕ}
    (turn : p.turn ≠ c) (ok : against e p t)
    (next : ∀ q x, q.turn = c → t q x → MateBy r c n q) :
    MateBy r c n p := by
  simp only [against,Bool.and_eq_true,Bool.or_eq_true,Exec.inCheck_iff,
    List.all_eq_true,e.complete,Exec.play_eq] at ok
  by_cases act : HasMove r p
  · refine .resist turn act fun x hx ↦ next _ x (Color.other_of_ne turn) (ok.2 x hx)
  have nil : e.list p = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    exact fun m h ↦ act ⟨m,(e.complete p m).mp h⟩
  exact .mate turn ⟨ok.1.resolve_right (by simp [nil]),act⟩

theorem sound {s : Script} (turn : p.turn = c) (ok : run e s p m) :
    MateBy r c s.height p := by
  induction s generalizing p m with
  | stop => contradiction
  | play a tail ih =>
    simp only [run,Bool.and_eq_true,e.correct,Exec.play_eq] at ok
    have other : (applyPly p a).turn ≠ c := by
      change p.turn.other ≠ c
      rw [turn]; cases c <;> decide
    exact .strike turn ok.1 (audit other ok.2 (fun _ _ t h ↦ ih t h))
  | ifWas z a b ha hb =>
    rw [run] at ok
    split at ok
    · exact (ha turn ok).longer (le_max_left ..)
    exact (hb turn ok).longer (le_max_right ..)
  | landed z a b ha hb =>
    rw [run] at ok
    split at ok
    · exact (ha turn ok).longer (le_max_left ..)
    exact (hb turn ok).longer (le_max_right ..)

theorem force {s : Script} (turn : p.turn ≠ c) (ok : test e s p) :
    MateBy r c s.height p := audit turn ok fun _ _ t h ↦ sound t h

end Script
end Chess.Small
