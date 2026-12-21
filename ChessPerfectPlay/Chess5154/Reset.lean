module

public import ChessPerfectPlay.Chess5154.Recall
public import ChessPerfectPlay.Chess5154.Optimal
public import ChessPerfectPlay.Chess5154.Sanctuary

@[expose] public section

/-!
# At a clock reset, the reduced game is exact again

The same legal policy works at every reachable history with clock zero.
An old key cannot matter to a new attack because every earlier state
has strictly larger material potential.
-/

namespace Chess

open Threat Progress

variable {c : Color} {g : Game}

theorem Sequence.rank_reset (h : Sequence g) (hz : g.current.halfmoveClock = 0)
    (c : Color) (p : Position) (hp : p ∈ g.previous) : rank c g.current < rank c p := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  let j : Fin g.positions.length := ⟨i.val + 1,Nat.succ_lt_succ i.isLt⟩
  have eq : g.positions.get j = p := hi
  obtain ⟨le,clk⟩ := h.distance j
  rw [eq] at le clk
  have strict : material g.current.board < material p.board := by
    refine le.lt_of_ne (fun he ↦ ?_)
    have same := clk he
    change g.current.halfmoveClock = _ + (i.val + 1) at same
    omega
  by_cases pos : 0 < cut c g.current
  · unfold rank
    omega
  have lt := cut_le c p
  unfold rank
  by_cases bad : cut c p = 101
  · have mate : IsCheckmate p := by
      rcases atCut c p with zero | hw
      · omega
      rw [bad] at hw
      by_contra nm
      have hclock := hw.clock (fun hm ↦ nm ((SamePosition.atClock _ _).mate.mp hm))
      exact (show ¬101 - 1 < 100 by decide) hclock
    have played : ∀ {u : Game}, Sequence u → ∀ q ∈ u.previous, HasLegalPly q := by
      intro u seq
      induction seq with
      | initial => simp [Game.initial]
      | @play u m _ legal ih =>
        intro q hp
        rcases List.mem_cons.mp hp with rfl | tail
        · exact ⟨_,legal⟩
        exact ih q tail
    exact (mate.2 (played h _ hp)).elim
  omega

theorem Threat.reset_fresh (tree : Threat c g.current) (path : Sequence g)
    (zero : g.current.halfmoveClock = 0) : Fresh c g :=
  ⟨tree,by omega,path.rank_reset zero c⟩

def WinsFrom (c : Color) (g : Game) : Prop :=
  ∃ s, IsLegalStrategy c s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat c w b = s → ResultsIn w b g (.win c)

theorem WinsFrom.excludes {d : Color} (win : WinsFrom d.other g) : ¬AvoidsFrom d g := by
  rintro ⟨s,hs,safe⟩
  obtain ⟨t,ht,take⟩ := win
  cases d with
  | white =>
    obtain ⟨_,play,avoid⟩ := safe s t hs ht rfl
    exact avoid (play.unique (take s t hs ht rfl))
  | black =>
    obtain ⟨_,play,avoid⟩ := safe t s ht hs rfl
    exact avoid (play.unique (take t s ht hs rfl))

namespace Exec

variable {w b : Strategy} {o : Outcome}

/-- A prescribed prefix can expire once the indicated history is reached. -/
def Uses (c : Color) (w b : Strategy) (n : ℕ) : Prop :=
  ∀ u : Game, n ≤ u.previous.length → u.current.turn = c →
    selectedAction w b u = policy u

theorem use_seat (eq : seat c w b = policy) (n : ℕ) : Uses c w b n := by
  intro g _ ht
  subst c
  cases turn : g.current.turn <;> simp [seat,selectedAction,turn] at eq ⊢ <;> rw [eq]

theorem finish_attack (play : ResultsIn w b g o) (fresh : Fresh c g)
    (uses : Uses c w b g.previous.length) : o = .win c := by
  induction play with
  | automatic res => exact fresh.automatic res
  | @claimDraw g picked hl =>
    by_cases turn : g.current.turn = c
    · have step := attack_optimal fresh hl.live turn
      rw [←uses g le_rfl turn,picked] at step
      exact step
    exact (fresh.no_claim turn hl.live hl.2).elim
  | @play g _ m picked hl _ ih =>
    apply ih
    · by_cases turn : g.current.turn = c
      · have step := attack_optimal fresh hl.live turn
        rw [←uses g le_rfl turn,picked] at step
        exact step
      exact (fresh.reply turn hl.2).1
    exact fun u le ↦ uses u (Nat.le_trans (Nat.le_succ _) le)

theorem finish_defense (play : ResultsIn w b g o) (safe : Protected c g.current)
    (uses : Uses c.other w b g.previous.length) : o ≠ .win c := by
  induction play with
  | automatic res => exact safe.terminal res
  | claimDraw => exact fun bad ↦ by cases bad
  | @play g _ m picked hl _ ih =>
    apply ih
    · by_cases turn : g.current.turn = c
      · exact safe.enemy_move turn hl.2
      have eq := (Color.other_of_ne (Ne.symm turn)).symm
      have step := safe.own_move hl.live turn
      rw [←uses g le_rfl eq,picked] at step
      exact step
    exact fun u le ↦ uses u (Nat.le_trans (Nat.le_succ _) le)

theorem protect {p : Position} (safe : ¬Threat c p) (zero : p.halfmoveClock = 0) :
    Protected c p := by
  apply Protected.zero
  have h := mt (cut_iff c (p := p) (by omega)).mpr safe
  omega

end Exec

theorem wins_after_reset (reach : Reachable g) (zero : g.current.halfmoveClock = 0) :
    WinsFrom c g ↔ Threat c g.current := by
  constructor
  · rintro ⟨s,leg,attack⟩
    by_contra no
    have safe := Exec.protect no zero
    cases c with
    | white =>
      exact Exec.finish_defense (attack s _ leg (Exec.policy_legal _) rfl) safe
        (Exec.use_seat rfl _) rfl
    | black =>
      exact Exec.finish_defense (attack _ s (Exec.policy_legal _) leg rfl) safe
        (Exec.use_seat rfl _) rfl
  intro tree
  refine ⟨_,Exec.policy_legal c,fun w b hw hb eq ↦ ?_⟩
  obtain ⟨o,res⟩ := result_exists hw hb g reach
  have e := Exec.finish_attack res (tree.reset_fresh reach.sequence zero) (Exec.use_seat eq _)
  exact e ▸ res

theorem avoids_after_reset (reach : Reachable g) (zero : g.current.halfmoveClock = 0) :
    AvoidsFrom c g ↔ ¬Threat c.other g.current := by
  constructor
  · exact fun safe tree ↦ ((wins_after_reset reach zero).mpr tree).excludes safe
  intro no
  refine ⟨_,Exec.policy_legal c,fun w b hw hb eq ↦ ?_⟩
  obtain ⟨o,res⟩ := result_exists hw hb g reach
  exact ⟨o,res,Exec.finish_defense res (Exec.protect no zero)
    (by rw [Color.other_other]; exact Exec.use_seat eq _)⟩

end Chess
