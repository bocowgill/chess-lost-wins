module

public import ChessPerfectPlay.Chess5154.Median

@[expose] public section

/-!
# A restriction on a simultaneous discovered check

Write A for the board after White's move and B for the diagram after
the reflected move, before validating Black's final king safety.
A is safe for both kings. B is symmetric. A ray which was blocked
in A can only have opened through the reflected source.
-/

namespace Chess.Median

open Mirror

variable {a b : Board} {x y z k : Square} {v r : Piece} {p : Position} {m : Ply}

def Sideways (m : Ply) : Prop :=
  m.src.rank = m.dst.rank ∧ fileDistance m.src m.dst = 7 - 2 * m.src.rank.val

def Normal (v : Piece) (m : Ply) : Prop :=
  (v.kind = .king → m.dst.rank.val < 3) ∧ (v.kind = .queen → ¬Sideways m)

theorem high_gap (u : Low x) (w : Low z) :
    rankDistance x z < rankDistance (sq x) z := by
  unfold Low at u w
  simp only [rankDistance,Nat.dist,sr,rank]
  omega

theorem sidestep (u : Low m.src) (w : Low m.dst) (move : PieceMovement p v m)
    (sl : v.kind = .queen ∨ v.kind = .bishop)
    (gap : fileDistance m.dst (sq m.src) = rankDistance m.dst (sq m.src)) :
    v.kind = .queen ∧ Sideways m := by
  have delta := high_gap u w
  have eq : fileDistance m.src m.dst = rankDistance (sq m.src) m.dst := by
    simpa [fileDistance,rankDistance,Nat.dist_comm] using gap
  rcases sl with queen | bishop
  · rw [PieceMovement,queen] at move
    refine ⟨queen,?_⟩
    rcases move.1 with file | row | diag
    · simp [fileDistance,file] at eq
      omega
    · refine ⟨row,?_⟩
      rw [eq]
      simp only [rankDistance,sr,rank,Nat.dist,←row]
      unfold Low at u
      omega
    omega
  rw [PieceMovement,bishop] at move
  have diag := move.1
  omega

structure Copy (a b : Board) (v : Piece) (m : Ply) : Prop where
  low : Low m.src
  dest : Low m.dst
  safe : ∀ c, ¬InCheck a c
  after : b = fun s ↦ if s = sq m.dst then some (pc v)
    else if s = sq m.src then none else a s
  white : v.color = .white
  normal : Normal v m
  symmetric : Balanced b

namespace Copy

theorem back (s : Copy a b v m) (on : b z = some r) (away : z ≠ sq m.dst) :
    a z = some r := by
  simp only [s.after,ite_eq_right away] at on
  split at on
  · contradiction
  exact on

theorem vacant (s : Copy a b v m) (z : Square) (ne : z ≠ sq m.src)
    (empty : b z = none) : a z = none := by
  simp only [s.after,ite_eq_right ne] at empty
  split at empty
  · contradiction
  exact empty

theorem landing (s : Copy a b v m) : b m.dst = some v := by
  have on : b (sq m.dst) = some (pc v) := by simp [s.after]
  simpa using s.symmetric.turn on

theorem safe_copy (s : Copy a b v m) (move : PieceMovement p v m) : ¬InCheck b .black := by
  rintro ⟨k,king,z,r,on,col,hit⟩
  change r.color = .white at col
  have low := (s.symmetric.side z r on).mp col
  have flip : PieceAttacks b (pc r) (sq z) (sq k) := by
    have h := Mirror.attack.mpr hit
    rwa [s.symmetric.reflect] at h
  have flippedKing := s.symmetric.turn king
  have flippedOn := s.symmetric.turn on
  have loK : Low (sq k) := (s.symmetric.side _ _ flippedKing).mp rfl
  by_cases hz : z = m.dst
  · subst z
    have e := Option.some.inj (s.landing.symm.trans on)
    subst r
    by_cases hk : k = sq m.dst
    · rw [hk,sq_sq] at flippedKing
      have kk : v.kind = .king := congrArg Piece.kind (Option.some.inj (on.symm.trans flippedKing))
      have small := s.normal.1 kk
      rw [PieceAttacks,kk] at hit
      have near := hit.2.2
      simp only [hk,rankDistance,sr,rank,Nat.dist] at near
      omega
    have before : ¬PieceAttacks a v m.dst k :=
      fun check ↦ s.safe .black
        ⟨_,s.back king hk,_,_,s.back on (apart s.dest s.dest),col,check⟩
    obtain ⟨sl,delta,_⟩ := s.symmetric.diagonal on king col s.vacant hit before
    obtain ⟨queen,slide⟩ := sidestep s.low s.dest move sl delta
    exact s.normal.2 queen slide
  have before : ¬PieceAttacks a (pc r) (sq z) (sq k) :=
    fun check ↦ s.safe .white
      ⟨_,s.back flippedKing (apart loK s.dest),_,_,
        s.back flippedOn (mt sq_inj.mp hz),congrArg Color.other col,check⟩
  obtain ⟨_,gap,edge,_⟩ :=
    s.symmetric.diagonal flippedOn flippedKing (congrArg Color.other col) s.vacant flip before
  by_cases hk : k = sq m.dst
  · have onK : b (sq m.dst) = some (pc v) := by simp [s.after]
    rw [hk] at king
    have kk : v.kind = .king := congrArg Piece.kind (Option.some.inj (onK.symm.trans king))
    have small := s.normal.1 kk
    rw [PieceMovement,kk] at move
    rcases move with step | castle
    · have near := step.1
      rw [hk,sq_sq] at edge
      simp only [fileDistance,rankDistance,Nat.dist,sf,sr,rank] at near edge
      have le := s.low
      unfold Low at le
      omega
    obtain ⟨side,_,src,dst,_⟩ := castle
    rw [hk,sq_sq,src,dst] at edge
    revert edge
    cases p.turn <;> cases side <;> decide
  have first : ¬PieceAttacks a r z k :=
    fun check ↦ s.safe .black ⟨_,s.back king hk,_,_,s.back on (apart low s.dest),col,check⟩
  obtain ⟨_,other,_⟩ := s.symmetric.diagonal on king col s.vacant hit first
  have dl := high_gap s.low low
  rw [fd,rd] at gap
  simp only [fileDistance,rankDistance,Nat.dist,sf,sr,rank] at gap other dl
  omega

end Copy
end Chess.Median
