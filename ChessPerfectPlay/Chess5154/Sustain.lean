module

public import ChessPerfectPlay.Chess5154.Recovery
public import ChessPerfectPlay.Chess5154.CutPlan

@[expose] public section

/-!
# From an intact guard to the recovery defense

When an enemy offers a man en prise, the defender can take it and
continue a new patrol until at least one defending man has been lost.
-/

namespace Chess

open Cover Roster Exec

theorem Cover.Patrol.counter {d : Color} {S : Type} (F : Patrol d S) {i : S}
    {p : Position} {m : Ply} (turn : p.turn = d.other) (h : ReadyAt d (F.mask i) p)
    (hl : IsLegalPly p m) (watch : F.mask i m.dst ≠ none) (free : ¬IsCapture p m) :
    ∃ n, IsLegalPly (applyPly p m) n ∧ IsCapture (applyPly p m) n ∧
      F.OnDuty (applyPly (applyPly p m) n) := by
  have miss : ¬F.exit i m.dst := fun bad ↦ by
    obtain ⟨k,_,on⟩ := (F.hit h hl bad).1
    exact free (.inl (by rw [on]; simp))
  have test : (F.mask i m.dst).isSome = true := Option.isSome_iff_ne_none.mpr watch
  obtain ⟨j,x,pc,z⟩ := F.meet _ _ test miss
  have ht := turn.trans_ne (apart _)
  have fit := h.fit.after (F.secure i).localPieces ht h.ep hl.1
  have eq : p.turn.other = d := by rw [turn,Color.other_other]
  obtain ⟨leg,ready⟩ := Transfer.take (p := p) (m := m)
    (show Transfer p.turn.other (F.mask i) (F.mask j) x m.dst pc by rw [eq]; exact z)
    (by rw [eq]; exact F.secure j) hl (by rw [eq]; exact h.home) fit
  rw [eq] at ready
  obtain ⟨v,yes,_⟩ := landed hl.1
  exact ⟨_,leg,.inl (by change applyBoard p m m.dst ≠ none; rw [yes]; simp),j,ready⟩

namespace Battery

variable {d : Color} {p : Position} {a m : Ply}

def PendingTrade (d : Color) (p : Position) : Prop :=
  count d p.board = 16 ∧
    ((count d.other p.board = 16 ∧ Stage d p) ∨
     (count d.other p.board ≤ 15 ∧ (recovery d).OnDuty p))

def Mutual (d : Color) (p : Position) : Prop :=
  count d p.board = 15 ∧ count d.other p.board ≤ 15 ∧ p.halfmoveClock = 0

theorem unit_step (turn : p.turn = d) (move : IsLegalPly p m) :
    count d (applyPly p m).board = count d p.board := by
  subst d
  exact moving move

theorem loss_step (turn : p.turn = d) (move : IsLegalPly p m) (cap : IsCapture p m) :
    count d.other (applyPly p m).board + 1 = count d.other p.board := by
  subst d
  exact captured move cap

theorem holding (turn : p.turn = d) (self : count d p.board = 16)
    (opp : count d.other p.board = 16) (move : IsLegalPly p m)
    {r} (s : ReadyAt d (guard d r) (applyPly p m)) : PendingTrade d (applyPly p m) := by
  refine ⟨(unit_step turn move).trans self,?_⟩
  by_cases take : IsCapture p m
  · have loss := (loss_step turn move take).trans opp
    exact .inr ⟨(Nat.succ.inj loss).le,⟨.full,r⟩,s⟩
  exact .inl ⟨(untouched _ move take).trans opp,.both s⟩

theorem sustain (ht : p.turn = d.other) (full : count d p.board = 16)
    (enemy : count d.other p.board = 16) (s : Stage d p)
    (ha : IsLegalPly p a) (free : ¬IsCapture p a) :
    ∃ m, IsLegalPly (applyPly p a) m ∧ PendingTrade d (applyPly (applyPly p a) m) := by
  have own : (applyPly p a).turn = d := by
    change p.turn.other = d
    rw [ht,Color.other_other]
  have same := (untouched d ha free).trans full
  have them := (untouched d.other ha free).trans enemy
  cases s with
  | waiting eq =>
    subst d
    have h := fromBlack a ((Opening.first_iff _).mp ha)
    simp only [blackTest,Bool.and_eq_true,play_eq] at h
    obtain ⟨leg,safe,stage⟩ := develop h.2
    exact ⟨_,leg,(unit_step own leg).trans same,.inl ⟨(untouched _ leg safe).trans them,stage⟩⟩
  | one test =>
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 a ((mem_moves _ _).mpr ha)
    simp only [Bool.and_eq_true,legal_iff,play_eq] at ok
    exact ⟨_,ok.1.1.2,holding own same them ok.1.1.2 (ready_ok ok.2)⟩
  | @both _ r guardState =>
    obtain ⟨_,alt⟩ := guard_move ht guardState full ha
    rcases alt with ⟨_,_,hl,_,ready⟩ | ⟨watch,_⟩
    · exact ⟨_,hl,holding own same them hl ready⟩
    obtain ⟨n,hl,capture,active⟩ := (recovery d).counter (i := ⟨.full,r⟩) ht guardState ha
      watch free
    have loss := (loss_step own hl capture).trans them
    exact ⟨n,hl,(unit_step own hl).trans same,.inr ⟨(Nat.succ.inj loss).le,active⟩⟩

end Battery
end Chess
