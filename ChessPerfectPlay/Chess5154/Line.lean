module

public import ChessPerfectPlay.Chess5154.Spacing

@[expose] public section

/-!
# Lifting legal board lines to short histories in the original game

A legal path to mate certifies that its prefixes are not dead. The spacing theorem
then controls automatic repetition. An executable score sheet of both players'
moves is used only to witness a possible play, never a forced outcome.
-/

namespace Chess

theorem before_not_dead {p : Position} {m : Ply} (hl : IsLegalPly p m)
    (nd : ¬IsDeadPosition (applyPly p m)) : ¬IsDeadPosition p :=
  fun dead ↦ nd fun q h ↦ dead q (h.head ⟨_,hl,rfl⟩)

theorem Sequence.live {g : Game} (h : Sequence g) (early : g.previous.length < 16)
    (moves : HasLegalPly g.current) (nd : ¬IsDeadPosition g.current) : Live g := by
  rintro ⟨o,res⟩
  cases res with
  | checkmate hm => exact hm.2 moves
  | stalemate hs => exact hs.2 moves
  | deadPosition hd => exact nd hd
  | fivefoldRepetition _ rep =>
    have := h.repeated rep
    omega
  | seventyFiveMoveRule _ hc =>
    have := h.clock
    omega

namespace Line

open Exec

def step (g : Game) (m : Ply) : Game := ⟨play g.current m, g.current :: g.previous⟩

theorem step_eq (g : Game) (m : Ply) : step g m = g.play m := by
  simp [step, Game.play]

def run (g : Game) (ms : List Ply) : Game := ms.foldl step g

def valid (p : Position) : List Ply → Bool
  | [] => true
  | m :: ms => legal p m && valid (play p m) ms

def mateLine (g : Game) (ms : List Ply) : Bool :=
  valid g.current ms && mate (run g ms).current

variable {g : Game} {m : Ply} {ms : List Ply}

@[simp] theorem run_nil (g : Game) : run g [] = g := rfl

theorem run_cons (g : Game) (m : Ply) (ms : List Ply) :
    run g (m :: ms) = run (g.play m) ms := by
  change run (step g m) ms = _
  rw [step_eq]

theorem run_append (g : Game) (xs ys : List Ply) :
    run g (xs ++ ys) = run (run g xs) ys := List.foldl_append

@[simp] theorem length (g : Game) (ms : List Ply) :
    (run g ms).previous.length = g.previous.length + ms.length := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    rw [run_cons, ih, List.length_cons]
    change g.previous.length + 1 + ms.length = _
    omega

theorem valid_cons : valid g.current (m :: ms) = true ↔
    IsLegalPly g.current m ∧ valid (g.play m).current ms = true := by
  simp [valid, Game.play]

theorem not_dead (ok : valid g.current ms) (nd : ¬IsDeadPosition (run g ms).current) :
    ¬IsDeadPosition g.current := by
  induction ms generalizing g with
  | nil => exact nd
  | cons m ms ih =>
    obtain ⟨hl,hv⟩ := valid_cons.mp ok
    rw [run_cons] at nd
    exact before_not_dead hl (ih hv nd)

theorem mateLine.not_dead (h : mateLine g ms) : ¬IsDeadPosition g.current := by
  obtain ⟨ok,hm⟩ := Bool.and_eq_true_iff.mp h
  exact Line.not_dead ok fun hd ↦ hd _ .refl ((mate_iff _).mp hm)

theorem next (hg : Reachable g) (ok : valid g.current (m :: ms))
    (early : g.previous.length < 16) (nd : ¬IsDeadPosition g.current) :
    IsLegalAction g (.play m) := by
  have h := (valid_cons.mp ok).1
  exact ⟨hg.sequence.live early ⟨m,h⟩ nd, h⟩

theorem reachable (hg : Reachable g) (ok : valid g.current ms)
    (early : (run g ms).previous.length ≤ 16)
    (nd : ¬IsDeadPosition (run g ms).current) : Reachable (run g ms) := by
  induction ms generalizing g with
  | nil => exact hg
  | cons m ms ih =>
    have before : g.previous.length < 16 := by
      rw [length, List.length_cons] at early
      omega
    have hl := next hg ok before (not_dead ok nd)
    rw [run_cons] at early nd ⊢
    exact ih (.play hg hl) (valid_cons.mp ok).2 early nd

/-- Follow the indexed moves whenever legal, with an off-line fallback. -/
noncomputable def book (xs : List Ply) (g : Game) : Action :=
  match xs[g.previous.length]? with
  | none => fallback g
  | some m => if legal g.current m then .play m else fallback g

theorem book_legal (xs : List Ply) (c : Color) : IsLegalStrategy c (book xs) := by
  intro g hr ht live
  unfold book
  have hf := fallback_legal c g hr ht live
  split
  · exact hf
  split
  · exact ⟨live,(legal_iff _ _).mp (by assumption)⟩
  · exact hf

theorem book_move {xs : List Ply} (index : xs[g.previous.length]? = some m)
    (hl : IsLegalPly g.current m) : book xs g = .play m := by
  simp [book, index, hl]

theorem realizes {xs : List Ply} (start : xs.drop g.previous.length = ms)
    (hg : Reachable g) (check : mateLine g ms) (early : (run g ms).previous.length ≤ 16) :
    Ends (book xs) (book xs) g (run g ms) (.win (run g ms).current.turn.other) := by
  induction ms generalizing g with
  | nil => exact .automatic (.checkmate ((mate_iff _).mp (Bool.and_eq_true_iff.mp check).2))
  | cons m ms ih =>
    have before : g.previous.length < 16 := by
      rw [length, List.length_cons] at early
      omega
    have hl := next hg (Bool.and_eq_true_iff.mp check).1 before (mateLine.not_dead check)
    have idx := congrArg List.head? start
    simp only [List.head?_drop, List.head?_cons] at idx
    have sel := book_move idx hl.2
    have eq : selectedAction (book xs) (book xs) g = .play m := by
      cases ht : g.current.turn <;> simp [selectedAction, ht, sel]
    have rest : xs.drop (g.play m).previous.length = ms := by
      change xs.drop (g.previous.length + 1) = ms
      rw [← List.drop_drop, start]
      rfl
    simp only [mateLine, Bool.and_eq_true, run_cons, valid_cons] at check
    rw [run_cons] at early ⊢
    exact .play eq hl (ih rest (.play hg hl) (Bool.and_eq_true_iff.mpr ⟨check.1.2,check.2⟩) early)

end Line
end Chess
