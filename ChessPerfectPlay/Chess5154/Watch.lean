module

public import ChessPerfectPlay.Chess5154.Recapture

@[expose] public section

/-!
# A calculus for strategies on partial boards

Every prescribed square contains a friendly piece or is a known vacancy.
A transition moves a named reserve. Arbitrary contents on the remaining
squares stay hidden. Off the mask, even a promotion or a capture need not
affect the local proof.
-/

namespace Chess.Cover

open Shelter Exec

def Refines (t u : Mask) : Prop := ∀ s v, u s = some v → t s = some v

structure Secure (d : Color) (t : Mask) : Prop where
  localPieces : Domestic t d
  covers : screen t d
  known : ∀ s ∈ jumps d, (t s).isSome = true

structure ReadyAt (d : Color) (t : Mask) (p : Position) : Prop where
  home : Home d p.board
  fit : Fits t p.board
  ep : p.enPassantTarget = none

variable {t u : Mask} {d : Color} {p : Position} {m : Ply}
  {x y : Square} {pc : Piece} {b : Board}

theorem Refines.fits (h : Refines t u) (fit : Fits t b) : Fits u b :=
  fun s v hs ↦ fit s v (h s v hs)

theorem Secure.safe (h : Secure d t) (home : Home d b)
    (fit : Fits t b) : ¬InCheck b d := by
  apply Cover.safe fit h.covers home
  intro s hj he
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (h.known _ hj)
  have eq := (fit _ _ hv).symm.trans he
  rw [eq] at hv
  exact apart d (h.localPieces.ours _ _ hv)

/-- A directed reserve transfer. It can consume an intruder, or, for a
non-pawn, move onto the known empty destination. -/
structure Transfer (d : Color) (t u : Mask) (x y : Square) (pc : Piece) : Prop where
  source : t x = some (some pc)
  color : pc.color = d
  ordinary : pc.kind ≠ .king
  apart : x ≠ y
  promotes : ValidPromotion pc ⟨x,y,none⟩
  hits : PieceAttacks (dense t) pc x y
  update : Refines (t.shift x y pc) u

def Room (p : Position) (pc : Piece) (y : Square) : Prop :=
  (p.board y = none ∧ pc.kind ≠ .pawn) ∨
    ∃ v, p.board y = some v ∧ v.color = pc.color.other ∧ v.kind ≠ .king

private theorem move_of_attack (room : Room p pc y) (h : PieceAttacks p.board pc x y) :
    PieceMovement p pc ⟨x,y,none⟩ := by
  cases k : pc.kind <;> simp only [PieceAttacks,PieceMovement,k] at h ⊢
  · exact .inl h.2
  · exact h.2
  · exact h.2
  · exact h.2
  · exact h
  · exact .inr (.inr (.inl ⟨h,room.resolve_left (fun he ↦ he.2 k)⟩))

theorem Transfer.realize (z : Transfer p.turn t u x y pc) (secure : Secure p.turn u)
    (home : Home p.turn p.board) (fit : FitsOff t p.board y) (room : Room p pc y) :
    IsLegalPly p ⟨x,y,none⟩ ∧ ReadyAt p.turn u (applyPly p ⟨x,y,none⟩) := by
  have hs := fit x z.apart _ z.source
  have pass : pc.kind ≠ .pawn ∨ p.board y ≠ none := by
    rcases room with h | ⟨v,hv,_⟩
    · exact .inl h.2
    exact .inr (by rw [hv]; simp)
  have upd := replace_board hs z.ordinary pass
  have hm := recover_home home z.ordinary upd
  have hn := z.update.fits (recover_mask fit upd)
  refine ⟨⟨⟨_,hs,z.color,z.apart,?_,z.promotes,
    move_of_attack room (attack_dense fit z.hits)⟩,secure.safe hm hn⟩,hm,hn,?_⟩
  · unfold DestinationAllowed
    rcases room with h | ⟨v,hv,c,k⟩
    · simp [h.1]
    simp [hv,show v.color = p.turn.other by rw [c,z.color],k]
  · change nextEnPassantTarget p ⟨x,y,none⟩ = none
    rcases pass with hp | hp
    · simp [nextEnPassantTarget,hs,hp]
    simp [nextEnPassantTarget,hs,IsPawnDoubleAdvance,hp]

theorem Transfer.wait (z : Transfer p.turn t u x y pc) (secure : Secure p.turn u)
    (home : Home p.turn p.board) (fit : Fits t p.board)
    (empty : t y = some none) (nonpawn : pc.kind ≠ .pawn) :
    IsLegalPly p ⟨x,y,none⟩ ∧ ReadyAt p.turn u (applyPly p ⟨x,y,none⟩) :=
  z.realize secure home (fun s _ ↦ fit s) (.inl ⟨fit _ _ empty,nonpawn⟩)

theorem Transfer.take (z : Transfer p.turn.other t u x m.dst pc)
    (secure : Secure p.turn.other u) (hl : IsLegalPly p m)
    (home : Home p.turn.other p.board) (fit : FitsOff t (applyBoard p m) m.dst) :
    IsLegalPly (applyPly p m) ⟨x,m.dst,none⟩ ∧
      ReadyAt p.turn.other u (applyPly (applyPly p m) ⟨x,m.dst,none⟩) := by
  have hs := fit _ z.apart _ z.source
  obtain ⟨v,hv,hc,hk⟩ := king_excluded hl ⟨_,_,hs,z.color,attack_dense fit z.hits⟩
  exact z.realize (p := applyPly p m) secure (home.after hl.1 (Ne.symm (Cover.apart _))) fit
    (.inr ⟨v,hv,by rw [z.color,Color.other_other]; exact hc,hk⟩)

end Chess.Cover
