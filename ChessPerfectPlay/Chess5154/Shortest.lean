module

public import ChessPerfectPlay.Chess5154.Zone

@[expose] public section

/-!
# Playing a shortest attack in the fixed-hazard game

After each ply re-optimize the maximum remaining number of moves.
All earlier nodes since the start need more moves than the current
budget. A recurrence could only worsen the clock, so it cannot occur.
This holds for every defender reply, even a move only announced.
-/

namespace Chess.History

structure Front (c : Color) (old : List Position) (g : Game) : Prop where
  sequence : Sequence g
  record : ∃ (past : List Position) (n : ℕ), g.previous = past ++ old ∧
    Race c (stale old) n g.current ∧ ∀ q ∈ past, ¬ Race c (stale old) n q

def Ready (c : Color) (old : List Position) (g : Game) : Prop :=
  Front c old g ∧ (g.current.turn = c → ¬g.RepeatedAtLeast 5)

variable {old : List Position} {c : Color} {g : Game}

theorem earlier_clock (path : Sequence g) {q : Position}
    (mem : q ∈ g.previous) (eq : SamePosition q g.current) :
    q.halfmoveClock ≤ g.current.halfmoveClock := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show q ∈ g.positions from List.mem_cons.mpr (.inr mem))
  have hd := path.distance i
  rw [hi] at hd
  have := hd.2 (congrArg Progress.material eq.board.symm)
  omega

theorem Front.tree (h : Front c old g) : CanWin c (stale old) g.current := by
  obtain ⟨_,_,_,tree,_⟩ := h.record
  exact tree.bounded

theorem Front.exact_count (h : Front c old g) :
    (g.previous.map stamp).count (stamp g.current) =
      (old.map stamp).count (stamp g.current) := by
  obtain ⟨past,n,split,tree,more⟩ := h.record
  have miss : stamp g.current ∉ past.map stamp := by
    intro hit
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hit
    have eq := stamp_eq.mp he
    have mem : q ∈ g.previous := by rw [split]; exact List.mem_append_left _ hq
    exact more q hq (tree.lower eq.symm (earlier_clock h.sequence mem eq))
  rw [split,List.map_append,List.count_append,List.count_eq_zero_of_not_mem miss,zero_add]

theorem Front.no_third (h : Front c old g) (ok : Clear (stale old) g.current) :
    ¬g.RepeatedAtLeast 3 := by
  rw [three, mem_stale, h.exact_count, ← mem_stale]
  exact ok.2

theorem Front.shortest (h : Front c old g) (moves : HasLegalPly g.current) :
    ∃ n, Race c (stale old) (n+1) g.current ∧
    ∀ m, IsLegalPly g.current m → Race c (stale old) n (applyPly g.current m) →
      Front c old (g.play m) := by
  classical
  obtain ⟨past,N,split,tree,more⟩ := h.record
  have yes : ∃ k, Race c (stale old) k g.current := ⟨N,tree⟩
  have best := Nat.find_spec yes
  have upper := Nat.find_min' yes tree
  have least (k) (lt : k < Nat.find yes) := Nat.find_min yes lt
  cases e : Nat.find yes with
  | zero =>
    rw [e] at best
    cases best with
    | mate _ hm => exact (hm.2 moves).elim
  | succ n =>
    rw [e] at best upper least
    refine ⟨n,best,?_⟩
    intro m hm step
    refine ⟨h.sequence.play hm, g.current :: past, n, ?_, step, ?_⟩
    · change g.current :: g.previous = _
      rw [split]; rfl
    intro q hq same
    rcases List.mem_cons.mp hq with rfl | mem
    · exact least n (Nat.lt_succ_self n) same
    exact more q mem (same.mono (by omega))

theorem Front.defense (h : Front c old g) (opp : g.current.turn ≠ c)
    (moves : HasLegalPly g.current) :
    Clear (stale old) g.current ∧
      ∀ m, IsLegalPly g.current m → Clear (stale old) (applyPly g.current m) ∧
        Front c old (g.play m) := by
  obtain ⟨n,t,step⟩ := h.shortest moves
  cases t with
  | mate _ hm => exact (hm.2 moves).elim
  | attack ht => contradiction
  | defend _ ok _ clear child =>
    exact ⟨ok, fun m hm ↦ ⟨clear m hm, step m hm (child m hm)⟩⟩

theorem Front.no_claim (h : Front c old g) (opp : g.current.turn ≠ c)
    (live : Live g) : ¬CanClaimDraw g := by
  obtain ⟨ok,step⟩ := h.defense opp live.hasMove
  rintro ((now | ⟨m, hm, later⟩) | (clock | ⟨m, hm, clock⟩))
  · exact h.no_third ok now
  · exact (step m hm).2.no_third (step m hm).1 later
  · exact ok.1.not_ge clock
  · exact (step m hm).1.1.not_ge clock

theorem Ready.automatic {o : Outcome} (h : Ready c old g)
    (res : AutomaticOutcome g o) : o = .win c := by
  obtain ⟨_,n,_,attack,_⟩ := h.1.record
  cases res with
  | checkmate hm =>
    cases attack with
    | mate ht => exact congrArg Outcome.win (Color.other_of_ne ht)
    | attack _ _ hl => exact (hm.2 ⟨_,hl⟩).elim
    | defend _ _ moves => exact (hm.2 moves).elim
  | stalemate hs =>
    cases attack with
    | mate _ hm => exact (hs.1 hm.1).elim
    | attack _ _ hl => exact (hs.2 ⟨_,hl⟩).elim
    | defend _ _ moves => exact (hs.2 moves).elim
  | deadPosition hd => exact (attack.not_dead hd).elim
  | fivefoldRepetition noMate rep =>
    cases attack with
    | mate _ hm => contradiction
    | attack ht => exact (h.2 ht rep).elim
    | defend _ ok => exact (h.1.no_third ok (five_three rep)).elim
  | seventyFiveMoveRule noMate clock =>
    cases attack with
    | mate _ hm => contradiction
    | attack _ hc => omega
    | defend _ ok => have := ok.1; omega

theorem attack_zone (c : Color) (old : List Position) :
    Zone c (fun o ↦ o = .win c) (Ready c old) := by
  constructor
  · exact fun h ↦ h.automatic
  · intro g h live ht
    obtain ⟨n,t,step⟩ := h.1.shortest live.hasMove
    cases t with
    | mate hn | defend hn => contradiction
    | @attack _ _ m _ _ hl next =>
      refine ⟨.play m, ⟨live,hl⟩, step m hl next, ?_⟩
      change g.current.turn.other = c → _
      rw [ht]; cases c <;> simp [Color.other]
  · intro g a h opp hl
    cases a with
    | claimDraw => exact (h.1.no_claim opp hl.live hl.2).elim
    | play m =>
      obtain ⟨ok,front⟩ := (h.1.defense opp hl.live.hasMove).2 m hl.2
      exact ⟨front, fun _ hr ↦ front.no_third ok (five_three hr)⟩

theorem wins (reach : Reachable g) (yes : CanWin c (stale g.previous) g.current)
    (start : g.current.turn = c → ¬g.RepeatedAtLeast 5) : WinsFrom c g :=
  (attack_zone c g.previous).wins reach
    ⟨⟨reach.sequence, [], _, rfl, yes, fun _ hx ↦ (List.not_mem_nil hx).elim⟩,start⟩

end Chess.History
