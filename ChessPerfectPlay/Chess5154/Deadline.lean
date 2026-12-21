module

public import ChessPerfectPlay.Chess5154.Search

@[expose] public section

/-!
# What a depth bound says about the original game

A result includes the final history so that we can count played plies. A claim adds
no ply. This refinement does not add a horizon rule to chess.
-/

namespace Chess

/-- The final history that witnesses an actual result. -/
inductive Ends (w b : Strategy) : Game → Game → Outcome → Prop
  | automatic {g o} (res : AutomaticOutcome g o) : Ends w b g g o
  | claim {g} (chosen : selectedAction w b g = .claimDraw) (legal : IsLegalAction g .claimDraw) :
      Ends w b g g .draw
  | play {g t o m} (chosen : selectedAction w b g = .play m) (legal : IsLegalAction g (.play m))
      (next : Ends w b (g.play m) t o) : Ends w b g t o

theorem ResultsIn.end_exists {w b : Strategy} {g : Game} {o : Outcome}
    (res : ResultsIn w b g o) : ∃ t, Ends w b g t o := by
  induction res with
  | automatic ha => exact ⟨_, .automatic ha⟩
  | claimDraw hs hl => exact ⟨_, .claim hs hl⟩
  | play hs hl _ ih => exact ⟨_, .play hs hl ih.choose_spec⟩

theorem Ends.result {w b : Strategy} {g t : Game} {o : Outcome}
    (e : Ends w b g t o) : ResultsIn w b g o := by
  induction e with
  | automatic ha => exact .automatic ha
  | claim hs hl => exact .claimDraw hs hl
  | play hs hl _ ih => exact .play hs hl ih

theorem Ends.reachable {w b : Strategy} {g t : Game} {o : Outcome}
    (e : Ends w b g t o) (h : Reachable g) : Reachable t := by
  induction e with
  | automatic | claim => exact h
  | play _ hl _ ih => exact ih (.play h hl)

theorem Ends.unique {w b : Strategy} {g t u : Game} {a d : Outcome}
    (e : Ends w b g t a) (f : Ends w b g u d) : t = u ∧ a = d := by
  induction e with
  | automatic ha =>
    cases f with
    | automatic hb => exact ⟨rfl, ha.unique hb⟩
    | claim _ hl | play _ hl _ => exact (hl.live ⟨_, ha⟩).elim
  | claim hs hl =>
    cases f with
    | automatic ha => exact (hl.live ⟨_, ha⟩).elim
    | claim => exact ⟨rfl, rfl⟩
    | play ht _ _ => cases hs.symm.trans ht
  | play hs hl _ ih =>
    cases f with
    | automatic ha => exact (hl.live ⟨_, ha⟩).elim
    | claim ht _ => cases hs.symm.trans ht
    | play ht _ next =>
      cases Action.play.inj (hs.symm.trans ht)
      exact ih next

theorem Ends.limit {w b : Strategy} {t : Game} {a : Outcome}
    (e : Ends w b .initial t a) : t.previous.length ≤ 19050 := by
  have h := (e.reachable .initial).budget
  omega

/-- One fixed legal policy suffices against all legal opposing policies. -/
def ForcesEnd (c : Color) (P : Game → Outcome → Prop) : Prop :=
  ∃ s, IsLegalStrategy c s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat c w b = s → ∃ t o, Ends w b .initial t o ∧ P t o

def WinsBy (c : Color) (n : ℕ) : Prop :=
  ForcesEnd c fun t o ↦ t.previous.length ≤ n ∧ o = .win c

def HoldsThrough (c : Color) (n : ℕ) : Prop :=
  ForcesEnd c fun t o ↦ t.previous.length ≤ n → o ≠ .win c.other

theorem WinsBy.excludes {c : Color} {n : ℕ} (h : WinsBy c n) : ¬HoldsThrough c.other n := by
  rintro ⟨t, ht, hv⟩
  obtain ⟨s, hs, hu⟩ := h
  have aux : ∃ w b, IsLegalStrategy .white w ∧ IsLegalStrategy .black b ∧
      seat c w b = s ∧ seat c.other w b = t := by
    cases c with
    | white => exact ⟨s, t, hs, ht, rfl, rfl⟩
    | black => exact ⟨t, s, ht, hs, rfl, rfl⟩
  obtain ⟨w, b, hw, hb, e₁, e₂⟩ := aux
  obtain ⟨g, a, ha, le, win⟩ := hu w b hw hb e₁
  obtain ⟨j, d, hd, qd⟩ := hv w b hw hb e₂
  obtain ⟨rfl, rfl⟩ := ha.unique hd
  exact qd le (by simpa using win)

def Keeps (I : Game → Prop) (P : Game → Outcome → Prop) (g : Game) : Action → Prop
  | .play m => I (g.play m)
  | .claimDraw => P g .draw

structure EndRegion (c : Color) (P : Game → Outcome → Prop) (I : Game → Prop) : Prop where
  start : I .initial
  terminal : ∀ {g o}, I g → AutomaticOutcome g o → P g o
  own : ∀ {g}, I g → Live g → g.current.turn = c →
    ∃ a, IsLegalAction g a ∧ Keeps I P g a
  opponent : ∀ {g a}, I g → g.current.turn ≠ c → IsLegalAction g a → Keeps I P g a

theorem EndRegion.sound {c : Color} {P : Game → Outcome → Prop} {I : Game → Prop}
    (h : EndRegion c P I) : ForcesEnd c P := by
  classical
  have choices (g : Game) : ∃ a, (Live g → IsLegalAction g a) ∧
      (I g → Live g → g.current.turn = c → Keeps I P g a) := by
    by_cases live : Live g
    · by_cases act : I g ∧ g.current.turn = c
      · obtain ⟨a, hl, hp⟩ := h.own act.1 live act.2
        exact ⟨a, fun _ ↦ hl, fun _ _ _ ↦ hp⟩
      · obtain ⟨a, hl⟩ := live.hasAction
        exact ⟨a, fun _ ↦ hl, fun hi _ ht ↦ (act ⟨hi, ht⟩).elim⟩
    · exact ⟨.claimDraw, fun hl ↦ (live hl).elim, fun _ hl _ ↦ (live hl).elim⟩
  choose s hs hp using choices
  refine ⟨s, fun g _ _ ↦ hs g, ?_⟩
  intro w b hw hb he
  have step (g : Game) (hi : I g) (a : Action) (ha : selectedAction w b g = a)
      (hl : IsLegalAction g a) : Keeps I P g a := by
    by_cases turn : g.current.turn = c
    · have eq : selectedAction w b g = s g := by
        subst c
        exact (show selectedAction w b g = seat g.current.turn w b g by
          cases ht : g.current.turn <;> simp [seat, selectedAction, ht]).trans (congrFun he g)
      rw [← ha, eq]
      exact hp g hi hl.live turn
    · exact h.opponent hi turn hl
  obtain ⟨o, ho⟩ := result_exists hw hb .initial .initial
  obtain ⟨t, ht⟩ := ho.end_exists
  refine ⟨t, o, ht, ?_⟩
  suffices safe : ∀ {g t o}, Ends w b g t o → I g → P t o from safe ht h.start
  intro g t o res
  induction res with
  | automatic ht => exact fun hi ↦ h.terminal hi ht
  | claim ha hl => exact fun hi ↦ step _ hi _ ha hl
  | play ha hl _ ih => exact fun hi ↦ ih (step _ hi _ ha hl)

namespace Within

variable {c : Color} {n k : ℕ} {g : Game}

/-- Keep the winning set for the remaining number of plies out of reach. -/
def Delay (c : Color) (n : ℕ) (g : Game) : Prop :=
  g.previous.length ≤ n → ¬Within c (n - g.previous.length) g.current ∧
    (g.current.turn ≠ c ∨ g.current.halfmoveClock < 100)

theorem delay (h : ¬Within c n initialPosition) : HoldsThrough c.other n := by
  apply EndRegion.sound (I := Delay c n)
  constructor
  · exact fun _ ↦ ⟨h, .inr (by decide)⟩
  · intro g o hi ha he
    simp only [Color.other_other]
    cases ha with
    | checkmate mate =>
      intro eq
      have ne : g.current.turn ≠ c := by
        have ht := Outcome.win.inj eq
        intro bad
        rw [bad] at ht
        cases c <;> contradiction
      exact (hi he).1 (.mate ne mate)
    | _ => exact fun h ↦ by contradiction
  · intro g hi live ht
    by_cases short : g.previous.length < n
    · by_cases claim : CanClaimFiftyMove g
      · exact ⟨.claimDraw, ⟨live, .inr claim⟩, fun _ h ↦ by contradiction⟩
      have hc : g.current.halfmoveClock < 100 := Nat.lt_of_not_ge fun k ↦ claim (.inl k)
      have quiet : ∀ m, IsLegalPly g.current m → (applyPly g.current m).halfmoveClock < 100 :=
        fun m hm ↦ Nat.lt_of_not_ge fun k ↦ claim (.inr ⟨m, hm, k⟩)
      have ne : g.current.turn ≠ c := by rw [ht]; cases c <;> decide
      have escape : ∃ m, IsLegalPly g.current m ∧
          ¬Within c (n - (g.previous.length + 1)) (applyPly g.current m) := by
        by_contra! bad
        apply (hi short.le).1
        rw [show n - g.previous.length = n - (g.previous.length + 1) + 1 by omega]
        exact .defend ne hc live.hasMove quiet bad
      obtain ⟨m, hm, safe⟩ := escape
      exact ⟨.play m, ⟨live, hm⟩, fun _ ↦ ⟨safe, .inr (quiet m hm)⟩⟩
    · obtain ⟨m, hm⟩ := live.hasMove
      refine ⟨.play m, ⟨live, hm⟩, ?_⟩
      intro le
      exact (short le).elim
  · intro g a hi hn hl
    cases a with
    | claimDraw => exact fun _ h ↦ by contradiction
    | play m =>
      intro le
      change g.previous.length + 1 ≤ n at le
      have own : g.current.turn = c := by
        have turn := congrArg Color.other (Color.other_of_ne hn)
        simpa using turn
      obtain ⟨bad, hc⟩ := hi (by omega)
      have clock := hc.resolve_left (not_not.mpr own)
      have next : (g.play m).current.turn ≠ c := by
        change g.current.turn.other ≠ c
        rw [own]
        cases c <;> decide
      refine ⟨fun child ↦ bad ?_, .inl next⟩
      rw [show n - g.previous.length = n - (g.previous.length + 1) + 1 by omega]
      exact .attack own clock hl.2 child

/-- A shortest attack with enough time left and no repetition along its prefix.
After a reset, earlier material is strictly larger. Along quiet plies the available
clock can only get worse, but the shortest attack gets strictly shorter. -/
structure Pace (c : Color) (n k : ℕ) (g : Game) : Prop where
  time : g.previous.length + k ≤ n
  tree : Within c k g.current
  least : ∀ i < k, ¬Within c i g.current
  earlier : ∀ q ∈ g.previous,
    Progress.material g.current.board < Progress.material q.board ∨
    (Progress.material g.current.board = Progress.material q.board ∧
      q.halfmoveClock ≤ g.current.halfmoveClock ∧ ¬Within c k q)

theorem Pace.once (h : Pace c n k g) {j : ℕ} (le : 2 ≤ j) : ¬g.RepeatedAtLeast j := by
  intro rep
  obtain ⟨q, hq, eq⟩ := rep.previous le
  rcases h.earlier q hq with lt | ⟨_, hc, hn⟩
  · rw [eq.board] at lt
    exact lt_irrefl _ lt
  · exact hn (h.tree.lower eq.symm hc)

def OnPace (c : Color) (n : ℕ) (g : Game) : Prop := ∃ k, Pace c n k g

theorem Pace.step (h : Pace c n (k+1) g) {m : Ply} (hl : IsLegalPly g.current m)
    (hw : Within c k (applyPly g.current m)) : OnPace c n (g.play m) := by
  classical
  have ex : ∃ i, Within c i (applyPly g.current m) := ⟨k, hw⟩
  let d := Nat.find ex
  have le : d ≤ k := Nat.find_min' ex hw
  refine ⟨d, ?_, Nat.find_spec ex, fun i lt ↦ Nat.find_min ex lt, ?_⟩
  · have time := h.time
    change g.previous.length + 1 + d ≤ n
    omega
  · intro q hq
    have past : Progress.material g.current.board < Progress.material q.board ∨
        (Progress.material g.current.board = Progress.material q.board ∧
         q.halfmoveClock ≤ g.current.halfmoveClock ∧ ¬Within c d q) := by
      rcases List.mem_cons.mp hq with rfl | old
      · exact .inr ⟨rfl, le_rfl, h.least _ (by omega)⟩
      · rcases h.earlier q old with lt | ⟨eq, hc, hn⟩
        · exact .inl lt
        · exact .inr ⟨eq, hc, fun fast ↦ hn (fast.mono (by omega))⟩
    change Progress.material (applyPly g.current m).board < Progress.material q.board ∨
      (Progress.material (applyPly g.current m).board = Progress.material q.board ∧
       q.halfmoveClock ≤ (applyPly g.current m).halfmoveClock ∧ ¬Within c d q)
    rcases Progress.step hl with ⟨lt, _⟩ | ⟨hm, hc⟩
    · exact .inl (lt.trans_le (past.elim (·.le) fun e ↦ e.1.le))
    · rcases past with lt | ⟨eq, clock, hn⟩
      · exact .inl (hm.trans_lt lt)
      · rcases lt_or_eq_of_le hm with lt | hm'
        · exact .inl (lt.trans_eq eq)
        · exact .inr ⟨hm'.trans eq, by omega, hn⟩

theorem winsBy (h : Within c n initialPosition) : WinsBy c n := by
  classical
  apply EndRegion.sound (I := OnPace c n)
  constructor
  · have ex : ∃ i, Within c i initialPosition := ⟨n, h⟩
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex, fun i ht ↦ Nat.find_min ex ht, ?_⟩
    · exact (Nat.zero_add _).trans_le (Nat.find_min' ex h)
    · exact fun _ hp ↦ (List.not_mem_nil hp).elim
  · rintro g o ⟨k, pace⟩ result
    have tree := pace.tree.threat
    refine ⟨(Nat.le_add_right _ _).trans pace.time, ?_⟩
    cases result with
    | checkmate hm => exact congrArg Outcome.win (tree.turn_of_mate hm)
    | stalemate hs => exact (tree.not_stale hs).elim
    | deadPosition hd => exact (tree.not_dead hd).elim
    | fivefoldRepetition _ rep => exact (pace.once (by decide) rep).elim
    | seventyFiveMoveRule hn hc => exact ((tree.clock hn).not_ge (by omega)).elim
  · rintro g ⟨k, pace⟩ live ht
    cases k with
    | zero => exact ((zero_iff.mp pace.tree).1 ht).elim
    | succ k =>
      obtain ⟨_, m, hm, hw⟩ := (attack_iff ht).mp pace.tree
      exact ⟨.play m, ⟨live, hm⟩, pace.step hm hw⟩
  · rintro g a ⟨k, pace⟩ ht hl
    have noMate : ¬IsCheckmate g.current := fun hx ↦ hl.live ⟨_, .checkmate hx⟩
    cases k with
    | zero => exact (noMate (zero_iff.mp pace.tree).2).elim
    | succ k =>
      obtain ⟨clock, _, all⟩ := ((defend_iff ht).mp pace.tree).resolve_left noMate
      cases a with
      | play m => exact pace.step hl.2 (all m hl.2).2
      | claimDraw =>
        rcases hl.2 with (now | ⟨m, hm, later⟩) | (hc | ⟨m, hm, hc⟩)
        · exact (pace.once (by decide) now).elim
        · obtain ⟨_, child⟩ := pace.step hm (all m hm).2
          exact (child.once (by decide) later).elim
        · exact (clock.not_ge hc).elim
        · exact ((all m hm).1.not_ge hc).elim

theorem winsBy_iff (c : Color) (n : ℕ) :
    WinsBy c n ↔ Within c n initialPosition :=
  ⟨fun hw ↦ Classical.byContradiction fun hn ↦ hw.excludes (delay hn), winsBy⟩

theorem holds_iff (c : Color) (n : ℕ) :
    HoldsThrough c.other n ↔ ¬Within c n initialPosition :=
  ⟨fun hh hw ↦ hw.winsBy.excludes hh, delay⟩

theorem wins_iff_deadline (c : Color) : Wins c ↔ WinsBy c 12700 := by
  rw [Threat.wins_iff, winsBy_iff, initial_threat]

theorem search_iff_win (c : Color) (n : ℕ) :
    Exec.search c n initialPosition = true ↔ WinsBy c n := by
  rw [Exec.search_iff, winsBy_iff]

end Within
end Chess
