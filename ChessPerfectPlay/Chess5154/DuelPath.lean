module

public import ChessPerfectPlay.Chess5154.DuelStart

@[expose] public section

/-!
# A common obstruction for either winner

Do not require the two first choices to be identical, or the
later positions to be symmetric individually. All moves are
made in real games. The proof can stop when none of the pairs
of winning choices satisfies a geometric condition.
-/

namespace Chess.Initiative

open Tempo.Grid

variable {c : Color} {g h u v : Game} {a b : Ply}

/-- A rule selects pairs to try. Produce a later checkpoint with
both wins preserved whenever the rule permits a pair. -/
abbrev Rule := Game → Game → Ply → Ply → Prop

inductive Along (c : Color) (R : Rule) (g h : Game) : Game → Game → Prop
  | start : Along c R g h g h
  | step {u v : Game} {a b} (before : Along c R g h u v) (l : Choice c u a)
      (r : Choice c v b) (use : R u v a b) : Along c R g h (run c u a b) (run c v b a)

def Trapped (c : Color) (R : Rule) (g h : Game) :=
  ∀ a b, Choice c g a → Choice c h b → ¬R g h a b

variable {R : Rule} {T : Game → Game → Prop}

theorem Along.length (s : Along c R g h u v) :
    ∃ k, u.previous.length = g.previous.length + 2*k ∧
      v.previous.length = h.previous.length + 2*k := by
  induction s with
  | start => exact ⟨0,by simp,by simp⟩
  | step _ _ _ _ ih =>
    obtain ⟨k,hu,hv⟩ := ih
    exact ⟨k+1,by simp only [run,Game.play,List.length_cons]; omega,
      by simp only [run,Game.play,List.length_cons]; omega⟩

theorem Along.chase {u v : Game} (s : Along c R g h u v) (t : T u v)
    (length : ∀ i j, T i j → Reachable i)
    (cont : ∀ i j a b, T i j → Choice c i a → Choice c j b → R i j a b →
      T (run c i a b) (run c j b a)) :
    ∃ i j, Along c R g h i j ∧ T i j ∧ Trapped c R i j := by
  by_cases hit : ∃ a b, Choice c u a ∧ Choice c v b ∧ R u v a b
  · obtain ⟨a,b,x,y,ok⟩ := hit
    have next := cont _ _ _ _ t x y ok
    exact Along.chase (s.step x y ok) next length cont
  exact ⟨u,v,s,t,fun a b x y ok ↦ hit ⟨a,b,x,y,ok⟩⟩
termination_by 19050 - u.previous.length
decreasing_by
  have le := (length _ _ next).budget
  simp only [run,Game.play,List.length_cons] at le ⊢
  omega

def stays (c : Color) : Rule := fun g h a b ↦
  ¬Clash (orient c g.current) (orient c h.current) a b

theorem Contest.exhaust (t : Contest c g h) :
    ∃ i j, Along c (stays c) g h i j ∧ Contest c i j ∧
      ∀ a b, Choice c i a → Choice c j b →
        Clash (orient c i.current) (orient c j.current) a b := by
  obtain ⟨i,j,path,endPair,stop⟩ := Along.chase (R := stays c) .start t
    (fun _ _ u ↦ u.left.full.reachable) (fun _ _ _ _ u p q r ↦ u.step p q r)
  exact ⟨i,j,path,endPair,fun a b x y ↦ Classical.byContradiction (stop a b x y)⟩

/-- Use the literal White start, or any one of the four knight
maneuvers with a winning Black response. -/
inductive Seed : Color → Game → Game → Prop
  | first : Seed .white .initial .initial
  | knight {i : Jump} {a : Move} (cell : Value .black (K i) a) :
      Seed .black (shortGame a) (longGame i a)

theorem Seed.start (yes : Wins c) (seed : Seed c g h) : Contest c g h := by
  cases seed with
  | first => exact white_start yes
  | knight cell => exact black_start yes cell

theorem seeded (yes : Wins c) : ∃ g h, Seed c g h := by
  cases c with
  | white => exact ⟨_,_,.first⟩
  | black =>
    obtain ⟨a,cell,_⟩ := knight yes 0
    exact ⟨_,_,.knight cell⟩

theorem common (yes : Wins c) :
    ∃ g h i j, Seed c g h ∧ Along c (stays c) g h i j ∧ Contest c i j ∧
      ∀ a b, Choice c i a → Choice c j b →
        Clash (orient c i.current) (orient c j.current) a b := by
  obtain ⟨g,h,s⟩ := seeded yes
  obtain ⟨i,j,path,t,fail⟩ := (s.start yes).exhaust
  exact ⟨g,h,i,j,s,path,t,fail⟩

end Chess.Initiative
