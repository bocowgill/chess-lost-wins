module

public import ChessPerfectPlay.Chess5154.Window
public import ChessPerfectPlay.Chess5154.Timing

@[expose] public section

/-!
# Replaying long reversible segments

Check the clock and the exact repetition count before every ply.
Nondeadness is established by an explicit continuation to mate.
-/

namespace Chess.History

open Line Exec

def earlier (g : Game) : List ℕ := (g.previous.take g.current.halfmoveClock).map stamp

theorem trim_count {g : Game} (h : Sequence g) :
    (g.previous.map stamp).count (stamp g.current) = (earlier g).count (stamp g.current) := by
  have no : stamp g.current ∉ (g.previous.drop g.current.halfmoveClock).map stamp := by
    intro bad
    obtain ⟨q,hq,e⟩ := List.mem_map.mp bad
    have high := older h hq
    rw [(stamp_eq.mp e).board] at high
    exact (lt_irrefl _ high)
  conv_lhs =>
    arg 2
    arg 2
    rw [← List.take_append_drop g.current.halfmoveClock g.previous]
  rw [List.map_append,List.count_append,List.count_eq_zero_of_not_mem no,add_zero]
  rfl

theorem repeats {g : Game} (h : Sequence g) (n : ℕ) :
    g.RepeatedAtLeast (n+1) ↔ n ≤ (earlier g).count (stamp g.current) := by
  rw [repeated]
  simp only [Game.positions,List.map_cons,List.count_cons_self,trim_count h,
    Nat.succ_le_succ_iff]

def below (g : Game) : Bool :=
  decide (g.current.halfmoveClock < 150 ∧ (earlier g).count (stamp g.current) < 4)

theorem still {g : Game} (path : Sequence g) (low : below g)
    (move : HasLegalPly g.current) (nd : ¬IsDeadPosition g.current) : Live g := by
  obtain ⟨clock,few⟩ := of_decide_eq_true low
  rintro ⟨_,stop⟩
  cases stop with
  | checkmate h => exact h.2 move
  | stalemate h => exact h.2 move
  | deadPosition h => exact nd h
  | fivefoldRepetition _ h => exact not_le_of_gt few ((repeats path 4).mp h)
  | seventyFiveMoveRule _ h => omega

def through : Game → List Ply → Bool
  | g,[] => below g
  | g,m :: ms => below g && legal g.current m && through (step g m) ms

theorem replay {g : Game} {ms : List Ply} (ok : through g ms) (reach : Reachable g)
    (nd : ¬IsDeadPosition (run g ms).current) :
    Reachable (run g ms) ∧ below (run g ms) ∧ ¬IsDeadPosition g.current := by
  induction ms generalizing g with
  | nil => exact ⟨reach,ok,nd⟩
  | cons m ms ih =>
    simp only [through,Bool.and_eq_true,legal_iff, step_eq] at ok
    rw [run_cons] at nd ⊢
    obtain ⟨⟨limit,hl⟩,rest⟩ := ok
    have validRest : ∀ {u xs}, through u xs → valid u.current xs := by
      intro u xs
      induction xs generalizing u with
      | nil => exact fun _ ↦ rfl
      | cons x xs recu =>
        simp only [through,valid,Bool.and_eq_true]
        exact fun a ↦ ⟨a.1.2,recu (u := step u x) a.2⟩
    have liveBoard := before_not_dead hl (Line.not_dead (validRest rest) nd)
    have live := still reach.sequence limit ⟨_,hl⟩ liveBoard
    obtain ⟨r,f,_⟩ := ih rest (reach.play ⟨live,hl⟩) nd
    exact ⟨r,f,liveBoard⟩

end Chess.History
