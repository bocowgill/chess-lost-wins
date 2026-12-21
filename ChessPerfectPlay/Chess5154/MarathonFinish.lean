module

public import ChessPerfectPlay.Chess5154.Marathon
public import ChessPerfectPlay.Chess5154.RookRight

@[expose] public section

/-!
# On the final tick a knight can give mate or trigger an automatic draw
-/

namespace Chess.Small.Wing.Run

open Bits Rejoin

def reconstruct (s : Cache) : Board := fun x ↦
  if In x then fixed x
  else if has s.wp x then some ⟨.white,.pawn⟩
  else if has s.bp x then some ⟨.black,.pawn⟩
  else if has s.pair.w x then some ⟨.white,.knight⟩
  else if has s.pair.b x then some ⟨.black,.knight⟩
  else none

def blank (s : Cache) : Position :=
  ⟨reconstruct s,s.pair.turn,⟨false,false,false,false⟩,none,s.clock⟩

variable {u g : Game} {n : ℕ} {P : Game → Prop}

theorem recover (h : Core g.current) : reconstruct (state g) = g.current.board := by
  funext x
  by_cases i : In x
  · rw [reconstruct,ite_eq_left i,h.same x i]
  simp only [reconstruct,ite_eq_right i,state,key,build,has_mask,on,decide_eq_true_eq]
  cases z : g.current.board x with
  | none => simp
  | some v =>
    have stay := h.reserve x i v z
    obtain ⟨d,k⟩ := v
    rcases stay with pawn | ⟨knight,_⟩
    · change k = .pawn at pawn
      subst k; cases d <;> simp
    · change k = .knight at knight
      subst k; cases d <;> simp

theorem Chain.noRights {d : Color} {side : CastleSide}
    (chain : Chain P g n u) (off : ¬Active d side g.current) :
    ¬Active d side u.current := by
  induction chain with
  | done _ => exact off
  | move _ l _ ih => exact ih fun ok ↦ off ((active_iff l).mp ok).1

theorem noEp (r : Reachable u) (high : 0 < u.current.halfmoveClock) :
    u.current.enPassantTarget = none := by
  cases r with
  | initial => rfl
  | @play g m _ l =>
    obtain ⟨v,s,_⟩ := l.2.1
    have non : v.kind ≠ .pawn := by
      intro pawn
      have eq : (g.play m).current.halfmoveClock = 0 := clock_zero (.inl ⟨v,s,pawn⟩)
      rw [eq] at high
      contradiction
    simp [Game.play,applyPly,nextEnPassantTarget,s,non]

set_option maxRecDepth 15000
set_option maxHeartbeats 16000000

theorem pinpoint (path : Chain Fire here 2247 u) (endp : finalTest (state u)) :
    u.current = blank last := by
  have eq : {state u with old := []} = last := of_decide_eq_true endp
  have clk : u.current.halfmoveClock = 149 := congrArg Cache.clock eq
  have ep := noEp path.last.path (by omega)
  have no (d : Color) (s : CastleSide) : ¬Active d s u.current :=
    path.noRights (by unfold Active; cases d <;> cases s <;> decide +kernel)
  have rights : u.current.castlingRights = ⟨false,false,false,false⟩ := by
    have a := no .white .kingside
    have b := no .white .queenside
    have c := no .black .kingside
    have d := no .black .queenside
    unfold Active at a b c d
    generalize u.current.castlingRights = y at a b c d ⊢
    cases y
    simp [CastlingRights.has] at a b c d
    simp [a,b,c,d]
  rw [←eq]
  change u.current =
    ⟨reconstruct (state u),u.current.turn,_,_,u.current.halfmoveClock⟩
  rw [recover path.last.test.1,←rights,←ep]

def finish := Line.move 5 3 4 1
def decline := Line.move 5 7 7 6

theorem closing :
    Exec.legal (blank last) finish = true ∧ Exec.legal (blank last) decline = true ∧
    Exec.mate (Exec.play (blank last) finish) = true ∧
    Exec.mate (Exec.play (blank last) decline) = false ∧
    (Exec.play (blank last) finish).halfmoveClock = 150 ∧
    (Exec.play (blank last) decline).halfmoveClock = 150 ∧
    (Exec.play (blank last) finish).turn.other = .black := by decide +kernel

theorem ending : ∃ u, Chain Fire here 2247 u ∧ u.current = blank last ∧
    IsLegalAction u .claimDraw ∧
    IsLegalAction u (.play finish) ∧ IsLegalAction u (.play decline) ∧
    (u.play finish).current.halfmoveClock = 150 ∧ (u.play decline).current.halfmoveClock = 150 ∧
    AutomaticOutcome (u.play finish) (.win .black) ∧ AutomaticOutcome (u.play decline) .draw := by
  obtain ⟨u,path,endp⟩ := construction
  have eq := pinpoint path endp
  have alive := path.last.live
  have result := closing
  simp only [Exec.legal_iff,Exec.play_eq,Bool.eq_false_iff,Exec.mate_iff,←eq] at result
  obtain ⟨f,d,mate,no,ft,dt,c⟩ := result
  have claim : 100 ≤ u.current.halfmoveClock := by rw [eq]; decide
  refine ⟨u,path,eq,⟨alive,.inr (.inl claim)⟩,⟨alive,f⟩,⟨alive,d⟩,ft,dt,?_,
    .seventyFiveMoveRule (fun x ↦ no ((Exec.mate_iff _).mpr x)) dt.ge⟩
  rw [←c]
  exact .checkmate mate

end Chess.Small.Wing.Run
