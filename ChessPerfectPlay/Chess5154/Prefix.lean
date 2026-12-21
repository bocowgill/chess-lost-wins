module

public import ChessPerfectPlay.Chess5154.Reset
public import ChessPerfectPlay.Chess5154.Uniform

@[expose] public section

/-!
# Prescribing an opening, then playing optimally

The prescribed moves constrain only an initial segment. Any illegal
off-line suggestion is replaced by an always legal policy. This is a
logical construction. Evaluating the global optimum is not expected to
be tractable.
-/

namespace Chess.Prefix

open Exec Threat Line

variable {w b : Strategy} {g : Game} {c : Color} {m : Ply} {xs : List Ply}

def script (xs : List Ply) (g : Game) : Action :=
  match xs[g.previous.length]? with
  | some q => if legal g.current q then .play q else policy g
  | none => policy g

theorem legal_script (c : Color) (xs : List Ply) : IsLegalStrategy c (script xs) := by
  intro g reach turn live
  have ok := policy_legal c g reach turn live
  unfold script
  split
  · split
    · exact ⟨live,(legal_iff ..).mp (by assumption)⟩
    exact ok
  exact ok

theorem given (i : xs[g.previous.length]? = some m) (leg : IsLegalPly g.current m) :
    script xs g = .play m := by simp [script,i,leg]

theorem later {n : ℕ} (enough : xs.length ≤ n) (atSeat : seat c w b = script xs) :
    Uses c w b n := by
  intro g le ht
  subst c
  have eq : selectedAction w b g = script xs g := by
    cases turn : g.current.turn <;> simp [seat,selectedAction,turn] at atSeat ⊢ <;> rw [atSeat]
  rw [eq,script,List.getElem?_eq_none (enough.trans le)]

def Follows (w b : Strategy) (g : Game) : List Ply → Prop
  | [] => True
  | m :: ms => selectedAction w b g = .play m ∧ IsLegalPly g.current m ∧ Follows w b (g.play m) ms

theorem Follows.valid (h : Follows w b g xs) : Line.valid g.current xs := by
  induction xs generalizing g with
  | nil => rfl
  | cons m ms ih => exact Line.valid_cons.mpr ⟨h.2.1,ih h.2.2⟩

theorem Follows.win (path : Follows w b g xs)
    (hw : IsLegalStrategy .white w) (hb : IsLegalStrategy .black b) (reach : Reachable g)
    (short : (run g xs).previous.length ≤ 16)
    (uses : Uses c w b (run g xs).previous.length)
    (zero : (run g xs).current.halfmoveClock = 0) (tree : Threat c (run g xs).current) :
    ResultsIn w b g (.win c) := by
  induction xs generalizing g with
  | nil =>
    obtain ⟨o,res⟩ := result_exists hw hb g reach
    have e := finish_attack res (tree.reset_fresh reach.sequence zero) uses
    exact e ▸ res
  | cons m ms ih =>
    have early : g.previous.length < 16 := by
      rw [Line.length,List.length_cons] at short
      omega
    have leg := Line.next reach path.valid early (Line.not_dead path.valid tree.not_dead)
    rw [run_cons] at short uses zero tree
    exact .play path.1 leg (ih path.2.2 (reach.play leg) short uses zero tree)

theorem step (res : ResultsIn w b g (.win c)) (sel : selectedAction w b g = .play m)
    (leg : IsLegalPly g.current m) : ResultsIn w b (g.play m) (.win c) := by
  cases res with
  | automatic result =>
    cases result with
    | checkmate mate => exact (mate.2 ⟨_,leg⟩).elim
  | play pick _ next =>
    cases Action.play.inj (pick.symm.trans sel)
    exact next

theorem attack (turn : g.current.turn = c) (res : ResultsIn w b g (.win c)) :
    ∃ a, IsLegalPly g.current a ∧ ResultsIn w b (g.play a) (.win c) := by
  cases res with
  | automatic result =>
    cases result with
    | checkmate _ => exact (g.current.turn.other_ne turn.symm).elim
  | play _ leg next => exact ⟨_,leg.2,next⟩

end Chess.Prefix
