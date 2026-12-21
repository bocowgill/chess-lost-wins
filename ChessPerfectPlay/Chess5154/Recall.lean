module

public import ChessPerfectPlay.Chess5154.Line

@[expose] public section

/-!
# Irreversible moves erase repetition opportunities

A repetition witness can only see entries since the last pawn move or capture.
This also lets us verify concrete lines of arbitrary length that keep the clock low.
-/

namespace Chess

namespace Sequence

open Progress

variable {g : Game}

/-- The material potential never increases. At equal potential the distance
in the history is exactly the change of the clock. -/
theorem distance (h : Sequence g) (i : Fin g.positions.length) :
    material g.current.board ≤ material (g.positions.get i).board ∧
    (material g.current.board = material (g.positions.get i).board →
      g.current.halfmoveClock = (g.positions.get i).halfmoveClock + i.val) := by
  induction h with
  | initial =>
    have h0 : i = ⟨0,by decide⟩ := Fin.ext (by
      have := i.isLt
      simp [Game.initial, Game.positions] at this
      omega)
    rw [h0]
    exact ⟨le_rfl,fun _ ↦ rfl⟩
  | @play g m prev hl ih =>
    obtain ⟨_ | i,hi⟩ := i
    · exact ⟨le_rfl,fun _ ↦ rfl⟩
    let j : Fin g.positions.length := ⟨i,Nat.lt_of_succ_lt_succ hi⟩
    obtain ⟨before,clk⟩ := ih j
    change material (applyPly g.current m).board ≤ material (g.positions.get j).board ∧
      (material (applyPly g.current m).board = material (g.positions.get j).board →
      (applyPly g.current m).halfmoveClock = (g.positions.get j).halfmoveClock + (j.val + 1))
    rcases Progress.step hl with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

theorem visible (h : Sequence g) (i : Fin g.positions.length)
    (hs : SamePosition (g.positions.get i) g.current) : i.val ≤ g.current.halfmoveClock := by
  have eq := (h.distance i).2 (congrArg material hs.board.symm)
  omega

theorem clock_min {n : ℕ} (h : Sequence g) (rep : g.RepeatedAtLeast n) :
    4 * (n - 1) ≤ g.current.halfmoveClock := by
  obtain ⟨f,inj,same⟩ := rep
  let r : Fin n → Fin (g.current.halfmoveClock / 4 + 1) := fun i ↦ ⟨(f i).val / 4,by
    have := h.visible (f i) (same i)
    omega⟩
  have rinj : Function.Injective r := by
    intro i j he
    have hv : (f i).val / 4 = (f j).val / 4 := congrArg Fin.val he
    have eq := (same i).trans (same j).symm
    apply inj
    rcases le_total (f i).val (f j).val with hi | hj
    · exact h.separated hi eq (by omega)
    · exact (h.separated hj eq.symm (by omega)).symm
  have bound := Fintype.card_le_of_injective r rinj
  simp only [Fintype.card_fin] at bound
  omega

theorem fresh (h : Sequence g) (small : g.current.halfmoveClock < 16)
    (moves : HasLegalPly g.current) (nd : ¬IsDeadPosition g.current) : Live g := by
  rintro ⟨_,res⟩
  cases res with
  | checkmate hm => exact hm.2 moves
  | stalemate hs => exact hs.2 moves
  | deadPosition hd => exact nd hd
  | fivefoldRepetition _ rep =>
    have := h.clock_min rep
    omega
  | seventyFiveMoveRule _ time => omega

end Sequence

namespace Line

open Exec

def clean (p : Position) : List Ply → Bool
  | [] => true
  | m :: ms => decide (p.halfmoveClock < 16) && legal p m && clean (play p m) ms

variable {g : Game} {ms : List Ply} {m : Ply}

theorem clean_cons : clean g.current (m :: ms) = true ↔
    g.current.halfmoveClock < 16 ∧ IsLegalPly g.current m ∧ clean (g.play m).current ms = true := by
  simp [clean,Game.play,and_assoc]

theorem clean_valid {p : Position} (h : clean p ms) : valid p ms := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    simp only [clean,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1.2,ih h.2⟩

theorem follow (hr : Reachable g) (h : clean g.current ms)
    (nd : ¬IsDeadPosition (run g ms).current) : Reachable (run g ms) := by
  induction ms generalizing g with
  | nil => exact hr
  | cons m ms ih =>
    obtain ⟨clk,hl,tail⟩ := clean_cons.mp h
    have live := hr.sequence.fresh clk ⟨_,hl⟩ (not_dead (clean_valid h) nd)
    rw [run_cons] at nd ⊢
    exact ih (.play hr ⟨live,hl⟩) tail nd

/-- Concrete contenders can follow a line from an arbitrary reachable history.
An arbitrary prefix of the book is ignored before the current history length. -/
theorem realize_clean {xs : List Ply} (index : xs.drop g.previous.length = ms)
    (hr : Reachable g) (h : clean g.current ms) (mate : IsCheckmate (run g ms).current) :
    Ends (book xs) (book xs) g (run g ms) (.win (run g ms).current.turn.other) := by
  induction ms generalizing g with
  | nil => exact .automatic (.checkmate mate)
  | cons m ms ih =>
    obtain ⟨clk,hl,tail⟩ := clean_cons.mp h
    have live := hr.sequence.fresh clk ⟨_,hl⟩
      (not_dead (clean_valid h) fun hd ↦ hd _ .refl mate)
    have idx := congrArg List.head? index
    simp only [List.head?_drop, List.head?_cons] at idx
    have sel := book_move idx hl
    have eq : selectedAction (book xs) (book xs) g = .play m := by
      cases ht : g.current.turn <;> simp [selectedAction,ht,sel]
    have rest : xs.drop (g.play m).previous.length = ms := by
      change xs.drop (g.previous.length + 1) = ms
      rw [← List.drop_drop,index]
      rfl
    rw [run_cons] at mate ⊢
    exact .play eq ⟨live,hl⟩ (ih rest (.play hr ⟨live,hl⟩) tail mate)

end Line
end Chess
