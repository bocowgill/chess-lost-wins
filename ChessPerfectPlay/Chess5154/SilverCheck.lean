module

public import ChessPerfectPlay.Chess5154.SilverKing

@[expose] public section

/-!
# Forcing the reply to stay on the smaller board
-/

namespace Chess.Small.Silver

variable {p q : Position} {b b' : Board} {x k : Square} {m : Ply} {v : Piece}

def Interfere (x k y : Square) := y = x ∨ OnOpenSegment x k y

instance (x k y : Square) : Decidable (Interfere x k y) := by
  unfold Interfere OnOpenSegment StrictlyBetween
  infer_instance

/-- Evasion of a specified check. No assumption on the number of checks. -/
theorem evade (ok : IsLegalPly p m) (ep : p.enPassantTarget = none)
    (king : p.board k = some ⟨p.turn,.king⟩)
    (piece : p.board x = some v) (them : v.color = p.turn.other)
    (check : PieceAttacks p.board v x k)
    (normal : ∀ w, p.board m.src = some w → w.color = p.turn → m.src ≠ kingHome w.color ∨ w.kind ≠ .king) :
    m.src = k ∨ Interfere x k m.dst := by
  obtain ⟨w,src,c,_,allowed,_⟩ := ok.1
  have update : applyBoard p m = fun s ↦ if s = m.dst then some (movedPiece w m)
      else if s = m.src then none else p.board s := by
    rcases normal _ src c with home|notKing
    · exact effect src home ep
    simp [applyBoard,src,castleSide?,notKing,IsEnPassant,ep]
  have keep : k ≠ m.dst := by
    intro eq
    rw [eq] at king
    simp [DestinationAllowed,king] at allowed
  have enemy : x ≠ m.src := by
    intro eq
    rw [eq,src,Option.some.injEq] at piece
    subst w
    rw [c] at them
    cases t : p.turn <;> rw [t] at them <;> contradiction
  by_contra fail
  simp only [Interfere,not_or] at fail
  have clear (h : PathClear p.board x k) : PathClear (applyBoard p m) x k := by
    intro s hs
    have diff : s ≠ m.dst := fun eq ↦ fail.2.2 (eq ▸ hs)
    simp [update,diff,h _ hs]
  apply ok.2
  refine ⟨k,by simp [update,keep,Ne.symm fail.1,king],
    x,v,by simp [update,enemy,Ne.symm fail.2.1,piece],them,?_⟩
  cases kind : v.kind <;> simp only [PieceAttacks,kind] at check ⊢ <;> tauto

structure Check (q : Position) (x k : Square) : Prop where
  turn : q.turn = .black
  king : q.board k = some ⟨.black,.king⟩
  zone : k ∈ [c7,b7,b6]
  loc : box.on x
  checker : ∃ v, q.board x = some v ∧ v.color = .white ∧ PieceAttacks q.board v x k
  stops : ∀ y, Interfere x k y → Hot y ∧ (y = c6 → q.board b7 ≠ none)
  rows : ∀ z, q.board z = some ⟨.black,.pawn⟩ → z.rank.val = 5

theorem Check.inside (h : Check q x k) : box.on k := by
  have := h.zone
  simp only [List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with rfl|rfl|rfl <;> decide

theorem Check.check (h : Check q x k) : InCheck q.board q.turn := by
  rw [h.turn]
  exact ⟨k,h.king,x,h.checker⟩

theorem Frame.home (f : Frame q p) (s : p.board m.src = some v) : m.src ≠ kingHome v.color ∨
    v.kind ≠ .king := by
  by_cases inside : box.on m.src
  · exact .inl (noHome inside _)
  exact .inr (f.rim.extra _ inside _ s).1

theorem Check.confined (h : Check q x k) (f : Frame q p) (ok : IsLegalPly p m) :
    box.on m.src ∧ box.on m.dst := by
  have t := f.turn.trans h.turn
  obtain ⟨a,src,c,pat⟩ := h.checker
  have check := (f.eq.attack h.loc h.inside).mpr pat
  have king := (f.eq _ h.inside).trans h.king
  obtain ⟨v,s,col,_,_,_,mo⟩ := ok.1
  have black := col.trans t
  have whereAt : m.src = k ∨ Interfere x k m.dst := by
    apply evade ok f.ep (by rw [t]; exact king) ((f.eq _ h.loc).trans src)
      (by rw [t]; exact c) check
    exact fun _ sw _ ↦ f.home sw
  rcases whereAt with mKing|block
  · have on : box.on m.src := mKing.symm ▸ h.inside
    have atSrc : p.board m.src = some ⟨.black,.king⟩ := by rwa [mKing]
    rw [atSrc,Option.some.injEq] at s
    subst v
    have step : fileDistance m.src m.dst ≤ 1 ∧ rankDistance m.src m.dst ≤ 1 := by
      rcases mo with a|⟨_,_,home,_⟩
      · exact a
      exact (noHome on _ home).elim
    refine ⟨on,?_⟩
    by_contra out
    apply f.rim.leave t atSrc ok on _ f.ep
    have near := h.zone
    rw [mKing] at step
    simp only [List.mem_cons,List.not_mem_nil,or_false] at near ⊢
    rcases near with rfl|rfl|rfl <;>
      simp only [c7,b7,b6,a8,b8,c8,d8,fileDistance,rankDistance,Nat.dist,Rect.on,box] at step out ⊢
    all_goals
      obtain ⟨src,dst,pr⟩ := m
      obtain ⟨l,r⟩ := dst
      simp only [Square.mk.injEq,Fin.ext_iff] at *
      omega
  obtain ⟨hot,alive⟩ := h.stops _ block
  refine ⟨?_,hot.on⟩
  by_contra out
  have clash := f.rim.motion hot out s black mo
  exact alive clash.1 ((f.eq b7 (by decide)).symm.trans clash.2)

end Chess.Small.Silver
