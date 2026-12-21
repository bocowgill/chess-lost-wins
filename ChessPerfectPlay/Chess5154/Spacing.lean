module

public import ChessPerfectPlay.Chess5154.Contact

@[expose] public section

/-!
# Repeated positions are at least four plies apart

After one side vacates a square, the other side cannot put that side's piece back.
This also bounds claims based on announced moves. The argument uses the original
repetition relation, including castling and en passant information.
-/

namespace Chess

open Cover

/-- A list of legal plies, allowing hypothetical continuations past a game result. -/
inductive Sequence : Game → Prop
  | initial : Sequence .initial
  | play {g m} : Sequence g → IsLegalPly g.current m → Sequence (g.play m)

theorem Reachable.sequence {g : Game} (h : Reachable g) : Sequence g := by
  induction h with
  | initial => exact .initial
  | play _ hl ih => exact .play ih hl.2

namespace Sequence

variable {p : Position} {m a : Ply} {g : Game}

theorem no_return (h : IsLegalPly p m) (k : IsLegalPly (applyPly p m) a) :
    ¬SamePosition p (applyPly (applyPly p m) a) := by
  intro same
  obtain ⟨pc,hs,ht,hn,_⟩ := h.1
  have free : (applyPly p m).board m.src = none := by
    change applyBoard p m m.src = none
    simp [applyBoard, hs, hn]
  let q := applyPly p m
  have back : applyBoard q a m.src = some pc := (same.1 m.src).symm.trans hs
  obtain ⟨u,hu,ht',_⟩ := k.1
  change q.board a.src = some u at hu
  change q.board m.src = none at free
  have no : u.color ≠ pc.color := by
    rw [ht', ht]
    exact apart _
  by_cases he : m.src = a.dst
  · simp only [applyBoard, hu, ite_eq_left he, Option.some.injEq] at back
    exact no ((moved_color u a).symm.trans (congrArg Piece.color back))
  cases hc : castleSide? u a <;>
    simp only [applyBoard, hu, ite_eq_right he, hc, free] at back <;> split_ifs at back
  have hcol := congrArg Piece.color (Option.some.inj back)
  exact no hcol

private theorem other_turn {p q : Position} (ht : q.turn = p.turn.other)
    (h : SamePosition p q) : False := apart _ (ht.symm.trans h.2.1.symm)

theorem head (h : Sequence g) (i : Fin g.positions.length)
    (same : SamePosition (g.positions.get i) g.current) (small : i.val < 4) :
    i.val = 0 := by
  obtain ⟨i,hi⟩ := i
  change i < 4 at small
  change i = 0
  cases i with
  | zero => rfl
  | succ i =>
    cases h with
    | initial => simp [Game.positions,Game.initial] at hi
    | @play g m h hm =>
      cases i with
      | zero => exact (other_turn (p := g.current) rfl same).elim
      | succ i =>
        cases h with
        | initial => simp [Game.positions,Game.play,Game.initial] at hi
        | @play u a h ha =>
          cases i with
          | zero => exact (no_return ha hm same).elim
          | succ i =>
            obtain rfl : i = 0 := by omega
            cases h with
            | initial => simp [Game.positions,Game.play,Game.initial] at hi
            | @play v b _ hb =>
              have ht : (applyPly (applyPly (applyPly v.current b) a) m).turn =
                  v.current.turn.other := Color.other_other _
              exact (other_turn ht same).elim

theorem separated (h : Sequence g) {i j : Fin g.positions.length}
    (le : i.val ≤ j.val) (eq : SamePosition (g.positions.get i) (g.positions.get j))
    (lt : j.val < i.val + 4) : i = j := by
  induction h with
  | initial =>
    have x := i.isLt
    have y := j.isLt
    simp [Game.initial, Game.positions] at x y
    exact Fin.ext (by omega)
  | @play g m h hm ih =>
    obtain ⟨_ | i,hi⟩ := i
    · have hz := head (.play h hm) j eq.symm lt
      exact Fin.ext hz.symm
    · obtain ⟨_ | j,hj⟩ := j
      · exact (Nat.not_succ_le_zero i le).elim
      · have h₁ : i < g.positions.length := Nat.lt_of_succ_lt_succ hi
        have h₂ : j < g.positions.length := Nat.lt_of_succ_lt_succ hj
        have he := ih (i := ⟨i,h₁⟩) (j := ⟨j,h₂⟩) (Nat.le_of_succ_le_succ le) eq
          (Nat.lt_of_succ_lt_succ lt)
        exact Fin.ext (congrArg Nat.succ (congrArg Fin.val he))

theorem repeated {n : ℕ} (h : Sequence g) (rep : g.RepeatedAtLeast n) :
    4 * (n - 1) ≤ g.previous.length := by
  obtain ⟨f, inj, same⟩ := rep
  let r : Fin n → Fin (g.previous.length / 4 + 1) := fun i ↦ ⟨(f i).val / 4, by
    have := (f i).isLt
    simp [Game.positions] at this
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

theorem clock (h : Sequence g) : g.current.halfmoveClock ≤ g.previous.length := by
  induction h with
  | initial => exact le_rfl
  | @play g m h hm ih =>
    change (applyPly g.current m).halfmoveClock ≤ (g.current :: g.previous).length
    rw [List.length_cons]
    rcases Progress.step hm with ⟨_,hr⟩ | ⟨_,hr⟩ <;> omega

theorem no_claim (h : Sequence g) (short : g.previous.length < 7) : ¬CanClaimDraw g := by
  rintro ((rep | ⟨m,hm,rep⟩) | clk | ⟨m,hm,clk⟩)
  · have := h.repeated rep
    omega
  · have := (h.play hm).repeated rep
    simp only [Game.play, List.length_cons] at this
    omega
  · have := h.clock
    omega
  · have := (h.play hm).clock
    change 100 ≤ (g.play m).current.halfmoveClock at clk
    rw [show (g.play m).previous.length = g.previous.length + 1 from rfl] at this
    omega

end Sequence
end Chess
