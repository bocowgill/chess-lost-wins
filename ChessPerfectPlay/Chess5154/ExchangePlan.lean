module

public import ChessPerfectPlay.Chess5154.GuardMove
public import ChessPerfectPlay.Chess5154.Deployment

@[expose] public section

/-!
# A defense up to the first trade

The defender can take the last mover or make another noncapturing
move into the formation. A noncapturing response is permitted only
if the hostile move was itself a noncapture.
-/

namespace Chess

/-- The states in I are positions with the attacker to play. -/
structure ExchangePlan (d : Color) (I : Position → Prop) : Prop where
  startWhite : initialPosition.turn = d →
    ∃ m, IsLegalPly initialPosition m ∧ ¬IsCapture initialPosition m ∧
    m.promotion = none ∧ I (applyPly initialPosition m)
  startBlack : initialPosition.turn ≠ d → I initialPosition
  reply : ∀ {p : Position} {a : Ply}, p.turn = d.other → I p → Roster.count d p.board = 16 →
    IsLegalPly p a → a.promotion = none ∧
    ∃ m, IsLegalPly (applyPly p a) m ∧ m.promotion = none ∧
      (m.dst = a.dst ∨ (¬IsCapture p a ∧ ¬IsCapture (applyPly p a) m ∧
        I (applyPly (applyPly p a) m)))

namespace Battery

open Exec Cover

inductive Stage (d : Color) : Position → Prop
  | waiting (eq : d = .black) : Stage d initialPosition
  | one {p} (ok : secondTest d p = true) : Stage d p
  | both {p r} (s : ReadyAt d (guard d r) p) : Stage d p

variable {p : Position} {d : Color} {a : Ply}

private theorem empty_jump (h : p.board a.dst = none)
    (far : rankDistance a.src a.dst = 2) : ¬IsCapture p a := by
  rintro (ne | ⟨pc,_,_,attack,_⟩)
  · exact ne h
  unfold rankDistance Nat.dist at far
  cases he : pc.color <;> simp only [PawnAttacks,he] at attack <;> omega

theorem develop (h : firstTest d p) :
    IsLegalPly p (first d) ∧ ¬IsCapture p (first d) ∧
    Stage d (applyPly p (first d)) := by
  simp only [firstTest,Bool.and_eq_true,legal_iff,Option.isNone_iff_eq_none,play_eq] at h
  refine ⟨h.1.1,?_,.one h.2⟩
  exact empty_jump h.1.2 (by cases d <;> decide)

private theorem secondClear (ok : secondTest d p) (hl : IsLegalPly p a) :
    a.promotion = none ∧
    ∃ m, IsLegalPly (applyPly p a) m ∧ m.promotion = none ∧
      (m.dst = a.dst ∨ (¬IsCapture p a ∧ ¬IsCapture (applyPly p a) m ∧
        Stage d (applyPly (applyPly p a) m))) := by
  obtain ⟨ep,all⟩ := Bool.and_eq_true_iff.mp ok
  have test := List.all_eq_true.mp all a ((mem_moves _ _).mpr hl)
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,legal_iff,play_eq,
    Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨empty,prom⟩,move⟩,hit⟩,guarded⟩ := test
  refine ⟨prom,second d,move,rfl,?_⟩
  rcases hit with same | vacant
  · exact .inl same
  refine .inr ⟨?_,?_,.both (ready_ok guarded)⟩
  · simp [IsCapture,empty,IsEnPassant,Option.isNone_iff_eq_none.mp ep]
  · exact empty_jump vacant (by cases d <;> decide)

theorem plan (d : Color) : ExchangePlan d (Stage d) := by
  constructor
  · intro h
    change Color.white = d at h
    subst d
    obtain ⟨legal,free,enter⟩ := develop fromWhite
    exact ⟨_,legal,free,rfl,enter⟩
  · intro h
    cases d with
    | white => exact (h rfl).elim
    | black => exact .waiting rfl
  · intro p a ht phase full ha
    cases phase with
    | waiting h =>
      subst d
      have test := fromBlack a ((Opening.first_iff _).mp ha)
      simp only [blackTest,Bool.and_eq_true,Option.isNone_iff_eq_none,play_eq] at test
      obtain ⟨legal,free,enter⟩ := develop test.2
      refine ⟨test.1.2,_,legal,rfl,.inr ⟨?_,free,enter⟩⟩
      simp [IsCapture,test.1.1,IsEnPassant,show initialPosition.enPassantTarget = none from rfl]
    | one ok => exact secondClear ok ha
    | @both _ r s =>
      obtain ⟨prom,next⟩ := guard_move ht s full ha
      refine ⟨prom,?_⟩
      rcases next with ⟨_,free,h,none,ready⟩ | ⟨_,x,_,h⟩
      · exact ⟨_,h,rfl,.inr ⟨free,none,.both ready⟩⟩
      · exact ⟨_,h,rfl,.inl rfl⟩

end Battery
end Chess
