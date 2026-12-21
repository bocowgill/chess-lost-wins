module

public import ChessPerfectPlay.Chess5154.MutualLoss

@[expose] public section

/-!
# A capture threshold equivalent to the conjecture

Count the men left to the attacker at the end of the actual game.
A king alone cannot deliver a legal checkmate. Thus a defense which
requires the loss of fifteen men for a win proves non-loss.
-/

namespace Chess

open Cover Roster

def Royal (c : Color) (b : Board) : Prop := ∃ x, b x = some ⟨c,.king⟩

namespace Royal

variable {c : Color} {p : Position} {g : Game} {m : Ply}

theorem initial (c : Color) : Royal c initialBoard := by
  exact ⟨kingHome c,by cases c <;> rfl⟩

theorem next (h : Royal c p.board) (move : IsLegalPly p m) :
    Royal c (applyPly p m).board := by
  obtain ⟨x,k⟩ := h
  obtain ⟨⟨pc,src,_,_,allowed,prom,shape⟩,_⟩ := move
  change Royal c (applyBoard p m)
  by_cases start : x = m.src
  · subst x
    rw [k] at src
    cases src
    have pr := Progress.no_promotion prom (by simp)
    exact ⟨m.dst,by simp [applyBoard,k,movedPiece,pr]⟩
  have dest : x ≠ m.dst := by
    rintro rfl
    simp [DestinationAllowed,k] at allowed
  refine ⟨x,?_⟩
  cases cast : castleSide? pc m with
  | none =>
    have notPawn : ¬(IsEnPassant p pc m ∧ x = enPassantCapturedSquare m) := by
      rintro ⟨ep,rfl⟩
      rw [ep.2.2.2.2] at k
      cases k
    simp [applyBoard,src,start,dest,cast,notPawn,k]
  | some side =>
    have always := Progress.castle_info cast shape
    have noRook : x ≠ rookHome pc.color side := by
      rintro rfl
      rw [always.2.2.2.1] at k
      cases k
    have noCross : x ≠ castleRookDestination pc.color side := by
      intro eq
      have hs := always.1
      simp only [PieceMovement,hs] at shape
      rcases shape with h | ⟨s,owner,_,hd,_,_,clear,_⟩
      · have dist : ∀ a s, ¬fileDistance (kingHome a) (castleKingDestination a s) ≤ 1 := by
          intro a s
          cases a <;> cases s <;> decide
        rw [always.2.1,always.2.2.1] at h
        exact dist _ _ h.1
      have col := show pc.color = p.turn from congrArg Piece.color owner
      have inj : ∀ a, Function.Injective (castleKingDestination a) := by
        intro a i j
        cases a <;> cases i <;> cases j <;> decide
      rw [← col,always.2.2.1] at hd
      obtain rfl := inj _ hd
      have empty := clear x (by
        rw [eq,always.2.1,← col]
        cases pc.color <;> cases side <;> decide)
      rw [empty] at k
      cases k
    simp [applyBoard,src,start,dest,cast,noRook,noCross,k]

theorem reached (c : Color) (hg : Reachable g) : Royal c g.current.board := by
  induction hg with
  | initial => exact initial _
  | play _ hl ih => exact ih.next hl.2

theorem last_safe (hg : Reachable g) : ¬InCheck g.current.board g.current.turn.other := by
  cases hg with
  | initial =>
    exact fun h ↦ (show Exec.inCheck initialBoard .black ≠ true by decide +kernel)
      ((Exec.inCheck_iff _ _).mpr h)
  | @play g m _ legal =>
    change ¬InCheck (applyBoard g.current m) g.current.turn.other.other
    rw [Color.other_other]
    exact legal.2.2

theorem count_pair {x y : Square} {b : Board} {k : PieceKind}
    (h : b x = some ⟨c,.king⟩) (other : b y = some ⟨c,k⟩) (ne : k ≠ .king) :
    2 ≤ count c b := by
  have diff : y ≠ x := by
    rintro rfl
    rw [other] at h
    cases h
    exact ne rfl
  unfold count
  have mem := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ mem,h,other]
  simp [unit]
  omega

theorem checker (reach : Reachable g) (h : IsCheckmate g.current) :
    2 ≤ count g.current.turn.other g.current.board := by
  obtain ⟨x,k⟩ := reached g.current.turn.other reach
  obtain ⟨⟨y,ky,z,⟨c,kind⟩,on,hc,attack⟩,_⟩ := h
  change c = g.current.turn.other at hc
  subst c
  apply count_pair k on
  intro king
  subst kind
  simp only [PieceAttacks] at attack
  apply last_safe reach
  refine ⟨z,on,y,_,ky,(Color.other_other _).symm,Ne.symm attack.1,?_,?_⟩
  · simpa [fileDistance,Nat.dist_comm] using attack.2.1
  · simpa [rankDistance,Nat.dist_comm] using attack.2.2

end Royal

theorem Ends.win_details {w b : Strategy} {g t : Game} {o : Outcome} {c : Color}
    (path : Ends w b g t o) (win : o = .win c) :
    t.current.turn.other = c ∧ IsCheckmate t.current := by
  induction path with
  | automatic res =>
    cases res with
    | checkmate h => exact ⟨Outcome.win.inj win,h⟩
    | _ => cases win
  | claim => cases win
  | play _ _ _ ih => exact ih win

/-- Against one selected legal policy, any opponent who wins must
have lost at least k men. The policy may depend on the chosen seat. -/
def Attrition (d : Color) (k : ℕ) : Prop :=
  ForcesEnd d fun t o ↦ o = .win d.other → count d.other t.current.board + k ≤ 16

namespace Attrition

variable {d : Color} {k j : ℕ}

theorem one (d : Color) : Attrition d 1 := by
  obtain ⟨s,leg,run⟩ := Battery.first_loss d
  refine ⟨_,leg,fun w b hw hb atSeat ↦ ?_⟩
  obtain ⟨_,_,path,less⟩ := run w b hw hb atSeat
  exact ⟨_,_,path,fun win ↦ Nat.succ_le_succ (less win).2⟩

theorem lower (h : Attrition d k) (le : j ≤ k) : Attrition d j := by
  obtain ⟨s,leg,run⟩ := h
  refine ⟨_,leg,fun w b hw hb atSeat ↦ ?_⟩
  obtain ⟨_,_,path,less⟩ := run w b hw hb atSeat
  exact ⟨_,_,path,fun win ↦ (Nat.add_le_add_left le _).trans (less win)⟩

theorem endpoint (d : Color) : Attrition d 15 ↔ Avoids d := by
  constructor
  · rintro ⟨s,leg,run⟩
    refine ⟨_,leg,fun w b hw hb atSeat ↦ ?_⟩
    obtain ⟨t,o,path,less⟩ := run w b hw hb atSeat
    refine ⟨_,path.result,fun win ↦ ?_⟩
    have small := less win
    obtain ⟨eq,mate⟩ := path.win_details win
    have large := Royal.checker (path.reachable .initial) mate
    rw [eq] at large
    omega
  · rintro ⟨s,leg,run⟩
    refine ⟨_,leg,fun w b hw hb atSeat ↦ ?_⟩
    obtain ⟨_,res,avoid⟩ := run w b hw hb atSeat
    obtain ⟨_,path⟩ := res.end_exists
    exact ⟨_,_,path,fun win ↦ (avoid win).elim⟩

theorem target : WhiteCanAvoidLoss ∧ BlackCanAvoidLoss ↔
    Attrition .white 15 ∧ Attrition .black 15 := by
  rw [endpoint,endpoint,white_avoids,black_avoids]

end Attrition
end Chess
