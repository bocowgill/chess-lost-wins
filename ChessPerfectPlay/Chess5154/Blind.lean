module

public import ChessPerfectPlay.Chess5154.CornerAttack

@[expose] public section

/-!
# Refuting straight-line attacks without a depth bound
-/

namespace Chess.Small.Script

def tests : Script → ℕ
  | .stop => 0
  | .play _ tail => tests tail
  | .landed _ yes no | .ifWas _ yes no => tests yes + tests no + 1

namespace Blind

def put : List Ply → Script → Script
  | [],s => s
  | a::as,s => .play a (put as s)

theorem snoc (xs : List Ply) (m : Ply) (s : Script) :
    put (xs ++ [m]) s = put xs (.play m s) := by
  induction xs <;> simp_all [put]

variable {r : Rules}

structure Task (r : Rules) where
  gen : Generator r
  base : Bool → Position
  omitMove : Bool → Ply

structure Sample where
  id : Bool
  first : Ply
  more : List Ply

variable (D : Task r)

def Fits (xs : List Ply) (s : Script) :=
  ∀ i, except D.gen (D.base i) (put xs s) (D.omitMove i) = true

def Refuted (xs : List Ply) := ∀ s, s.tests = 0 → ¬Fits D xs s

/-- An adversary supplies the alternating moves. The black moves need
not be checked here. A successful script would already imply legality. -/
def path (e : Generator r) : Position → List Ply → List Ply → Option Position
  | p,[],[] => some p
  | p,a::as,b::bs =>
    let q := Exec.play p a
    if e.ok q b then path e (Exec.play q b) as bs else none
  | _,_,_ => none

def sample (xs : List Ply) (u : Sample) : Option Position :=
  let p := D.base u.id
  if u.first ≠ D.omitMove u.id ∧ D.gen.ok p u.first = true then
    path D.gen (Exec.play p u.first) xs u.more
  else none

/-- The common first move must be legal at each sampled endpoint.
An invalid or empty collection of samples cannot prove anything. -/
def shared (xs : List Ply) : List Sample → Option (List Ply)
  | [] => none
  | u::us => do
    let p ← sample D xs u
    if us.isEmpty then return D.gen.list p
    let ms ← shared xs us
    return ms.filter (D.gen.ok p)

variable {e : Generator r} {p q : Position} {s : Script} {xs ys : List Ply} {u : Sample}

theorem trace {m : Ply} (line : path e p xs ys = some q)
    (forced : run e (put xs s) p m = true) : ∃ z, run e s q z = true := by
  induction xs generalizing p m ys with
  | nil =>
    cases ys with
    | nil => simp only [path,Option.some.injEq] at line; exact ⟨m,line ▸ forced⟩
    | cons => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [path] at line
      split at line
      next ok =>
        simp only [put,run,against,Bool.and_eq_true,List.all_eq_true,e.complete] at forced
        exact ih line (forced.2.2 b ((e.correct ..).mp ok))
      next => contradiction

theorem required (pass : Fits D xs s) (hit : sample D xs u = some p) :
    ∃ m, run D.gen s p m = true := by
  simp only [sample] at hit
  split at hit
  next ok =>
    have h := pass u.id
    simp only [except,List.all_eq_true,D.gen.complete,Bool.or_eq_true,beq_iff_eq] at h
    exact trace hit ((h u.first ((D.gen.correct ..).mp ok.2)).resolve_left ok.1)
  next => contradiction

theorem common {us : List Sample} {ms : List Ply}
    (blind : s.tests = 0) (pass : Fits D xs s) (hit : shared D xs us = some ms) :
    ∃ a t, s = .play a t ∧ a ∈ ms := by
  induction us generalizing ms with
  | nil => contradiction
  | cons u us ih =>
    rw [shared] at hit
    cases top : sample D xs u with
    | none => simp [top] at hit
    | some p =>
      obtain ⟨m,ok⟩ := required D pass top
      cases s with
      | stop => contradiction
      | ifWas | landed => simp [tests] at blind
      | play a t =>
        have valid := (Bool.and_eq_true_iff.mp ok).1
        refine ⟨a,t,rfl,?_⟩
        rw [top] at hit
        split at hit
        · change some (D.gen.list p) = some ms at hit
          rw [←Option.some.inj hit,D.gen.complete]
          exact (D.gen.correct ..).mp valid
        cases rest : shared D xs us with
        | none => simp [rest] at hit
        | some ns =>
          obtain ⟨b,t',eq,mem⟩ := ih rest
          cases eq
          simp [rest] at hit
          rw [←hit,List.mem_filter]
          exact ⟨mem,valid⟩

def narrow (xs : List Ply) (us : List Sample) (choices : List Ply) : Bool :=
  match shared D xs us with
  | none => false
  | some ms => ms.all fun m ↦ decide (m ∈ choices)

theorem cut {us : List Sample} {choices : List Ply}
    (check : narrow D xs us choices = true)
    (cont : ∀ a ∈ choices, Refuted D (xs ++ [a])) : Refuted D xs := by
  intro s blind pass
  unfold narrow at check
  cases h : shared D xs us with
  | none => simp [h] at check
  | some ms =>
    simp only [h,List.all_eq_true,decide_eq_true_eq] at check
    obtain ⟨a,t,rfl,mem⟩ := common D blind pass h
    apply cont a (check a mem) t blind
    simpa only [Fits,snoc] using pass

end Blind

end Chess.Small.Script
