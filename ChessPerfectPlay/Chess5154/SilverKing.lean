module

public import ChessPerfectPlay.Chess5154.SilverFrame

@[expose] public section

/-!
# The only interference from outside the 4×4 block
-/

namespace Chess.Small.Silver

variable {p q : Position} {x y : Square} {m : Ply} {v : Piece} {b : Board}

/-- The square of the white king, and every possible blocking or
capture square when trying to answer a check, lie here. -/
def Hot (z : Square) := z.file.val ≤ 2 ∧ 3 ≤ z.rank.val ∧ z.rank.val ≤ 5

instance (z : Square) : Decidable (Hot z) := by unfold Hot; infer_instance

theorem Hot.on (h : Hot y) : box.on y := by
  simp only [box,Rect.on,Hot] at *
  omega

theorem bishop (hot : Hot y) (site : x = a8 ∨ x = b8)
    (dir : fileDistance x y = rankDistance x y) (cl : PathClear b x y) :
    y = c6 ∧ b b7 = none := by
  obtain ⟨⟨f,hi⟩,⟨r,hj⟩⟩ := y
  rcases site with rfl | rfl <;>
    simp only [Hot,fileDistance,rankDistance,a8,b8,Nat.dist] at hot dir
  · have eq : (⟨⟨f,hi⟩,⟨r,hj⟩⟩ : Square) = c6 := by
      unfold c6
      simp only [Square.mk.injEq,Fin.ext_iff]
      omega
    rw [eq] at cl
    exact ⟨eq,cl _ (by simp [OnOpenSegment,StrictlyBetween,a8,b7,c6]; decide)⟩
  · omega

theorem Edge.threat (e : Edge b) (hot : Hot y)
    (out : ¬box.on x) (src : b x = some v) (black : v.color = .black)
    (hit : PieceAttacks b v x y) : y = c6 ∧ b b7 = none := by
  rcases (e.extra _ out _ src).2 with w|⟨k,site⟩|⟨k,far⟩|⟨k,far⟩
  · rw [black] at w; contradiction
  · simp only [PieceAttacks,k] at hit
    exact bishop hot site hit.2.1 hit.2.2
  · simp only [PieceAttacks,k,PawnAttacks,black,Hot,fileDistance,Nat.dist] at hit hot
    omega
  · simp only [PieceAttacks,k,Hot,fileDistance,Nat.dist] at hit hot
    omega

theorem Edge.motion (e : Edge p.board) (hot : Hot m.dst) (out : ¬box.on m.src)
    (src : p.board m.src = some v) (black : v.color = .black)
    (pat : PieceMovement p v m) : m.dst = c6 ∧ p.board b7 = none := by
  rcases (e.extra _ out _ src).2 with w|⟨k,site⟩|⟨k,far⟩|⟨k,far⟩
  · rw [black] at w; contradiction
  · simp only [PieceMovement,k] at pat
    exact bishop hot site pat.1 pat.2
  · simp only [PieceMovement,k,IsPawnAdvance,IsPawnDoubleAdvance,IsPawnCapture,
      IsEnPassant,PawnAttacks,black,Hot,fileDistance,Nat.dist,Fin.ext_iff] at pat hot
    rcases pat with ⟨a,_,b⟩|⟨a,_,_,b⟩|⟨⟨a,b⟩,_⟩|⟨_,⟨a,b⟩,_⟩ <;> omega
  · simp only [PieceMovement,k,Hot,fileDistance,Nat.dist] at pat hot
    omega

theorem Edge.leave (e : Edge p.board) (turn : p.turn = .black)
    (src : p.board m.src = some ⟨.black,.king⟩) (ok : IsLegalPly p m)
    (on : box.on m.src) (dst : m.dst ∈ [a8,b8,c8,d8])
    (ep : p.enPassantTarget = none) : False := by
  have target := ok.1
  obtain ⟨v,h,_,_,tgt,prom,_⟩ := target
  rw [src,Option.some.injEq] at h
  subst v
  have normal := effect src (noHome on _) ep
  have mv := Progress.no_promotion prom (by decide)
  have left : m.src ≠ e7 := fun a ↦ (by rw [a] at on; exact (by decide : ¬box.on e7) on)
  have right : m.src ≠ f7 := fun a ↦ (by rw [a] at on; exact (by decide : ¬box.on f7) on)
  have leapFails (z : Square) (hz : z ≠ m.src) (ne : z ≠ m.dst) (occ : p.board z = some wn)
      (jump : PieceAttacks (applyBoard p m) wn z m.dst) : False := by
    apply ok.2
    rw [turn]
    exact ⟨m.dst,by simp [normal,movedPiece,mv],z,wn,
      by simp [normal,ne,hz,occ],rfl,jump⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at dst
  rcases dst with a|a|a|a
  · simp [DestinationAllowed,a,e.left,bb,turn,Color.other] at tgt
  · simp [DestinationAllowed,a,e.right,bb,turn,Color.other] at tgt
  · exact leapFails e7 left.symm (by rw [a]; decide) e.near (by
      simp only [PieceAttacks,wn,a]; decide)
  · exact leapFails f7 right.symm (by rw [a]; decide) e.far (by
      simp only [PieceAttacks,wn,a]; decide)

theorem Frame.white (f : Frame q p) (king : ∀ x, q.board x = some ⟨.white,.king⟩ → x = c4)
    (safe : ¬InCheck q.board .white) : ¬InCheck p.board .white := by
  rintro ⟨k,hk,x,v,hx,hc,hit⟩
  have inside : box.on k := by
    by_contra no
    exact (f.rim.extra k no _ hk).1 rfl
  have kq := (f.eq _ inside).symm.trans hk
  by_cases i : box.on x
  · exact safe ⟨k,kq,x,v,(f.eq _ i).symm.trans hx,hc,(f.eq.attack i inside).mp hit⟩
  have hot : Hot k := by rw [king _ kq]; decide
  have bad := (f.rim.threat hot i hx hc hit).1
  rw [king _ kq] at bad
  exact (by decide : c4 ≠ c6) bad

end Chess.Small.Silver
