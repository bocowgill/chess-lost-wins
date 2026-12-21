module

public import ChessPerfectPlay.Chess5154.FirstContact

@[expose] public section

/-!
# Checking a finite family of partial boards

The test covers all choices of *landing square* at a time, independent of the
attacker's piece, origin, possible promotion and earlier history. No opponent
legal-move enumeration or bound on the number of rounds is used.
-/

namespace Chess.Cover

open Exec Shelter

def checkSecure (d : Color) (t : Mask) : Bool :=
  (squares.all fun s ↦ (t s).join.all (fun pc ↦ decide (pc.color = d))) &&
  ([CastleSide.kingside, .queenside].all fun side ↦
    decide (t (rookHome d.other side) = none ∧ t (castleRookDestination d.other side) = none)) &&
  screen t d && ((jumps d).all fun s ↦ (t s).isSome)

theorem secure_sound {d : Color} {t : Mask} (h : checkSecure d t) : Secure d t := by
  simp only [checkSecure,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨⟨?_,?_⟩,h.1.2,h.2⟩
  · intro s v hs
    simpa [hs] using h.1.1.1 s (mem_squares _)
  · exact fun side ↦ h.1.1.2 side (by cases side <;> decide)

instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment StrictlyBetween
  infer_instance

instance (b : Board) (x y : Square) : Decidable (PathClear b x y) :=
  decidable_of_iff ((squares.all fun s ↦
    decide (OnOpenSegment x y s → b s = none)) = true) (by simp [PathClear, imp_iff_not_or])

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (b : Board) (pc : Piece) (x y : Square) :
    Decidable (PieceAttacks b pc x y) := by
  unfold PieceAttacks
  cases pc.kind <;> simp only <;> infer_instance

def checkTransfer (d : Color) (t u : Mask) (x y : Square) (idle : Bool) : Bool :=
  (t x).join.any fun pc ↦
    decide (pc.color = d ∧ pc.kind ≠ .king ∧ x ≠ y ∧
      (idle = true → pc.kind ≠ .pawn) ∧ PieceAttacks (dense t) pc x y) &&
    promotionOK pc ⟨x,y,none⟩ &&
    (squares.all fun s ↦ (u s).all fun v ↦ decide (t.shift x y pc s = some v))

theorem transfer_sound {d : Color} {t u : Mask} {x y : Square} {idle : Bool}
    (h : checkTransfer d t u x y idle) :
    ∃ pc, Transfer d t u x y pc ∧ (idle = true → pc.kind ≠ .pawn) := by
  obtain ⟨pc,hv,ok⟩ := (Option.any_eq_true ..).mp h
  have src : t x = some (some pc) := by
    cases ht : t x <;> simp [ht] at hv ⊢
    exact hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,promotion_iff,List.all_eq_true,
    Option.all_eq_true] at ok
  obtain ⟨⟨⟨c,k,ne,np,hit⟩,prom⟩,after⟩ := ok
  exact ⟨pc,⟨src,c,k,ne,prom,hit,fun s ↦ after s (mem_squares _)⟩,np⟩

structure Book (S : Type) where
  mask : S → Mask
  waitMove : S → S × Square × Square
  counter : S → Square → Option (S × Square)

namespace Book

variable {S : Type} (B : Book S) (d : Color)

def checkIdle (i : S) : Bool :=
  let (j,x,y) := B.waitMove i
  decide (B.mask i y = some none) && checkTransfer d (B.mask i) (B.mask j) x y true

def checkLanding (i : S) (y : Square) : Bool :=
  match B.mask i y with
  | none => true
  | some v =>
    match B.counter i y with
    | none => v.isSome
    | some (j,x) => checkTransfer d (B.mask i) (B.mask j) x y false

def checkState (i : S) : Bool :=
  checkSecure d (B.mask i) && B.checkIdle d i && squares.all (B.checkLanding d i)

def leaves (i : S) (y : Square) : Prop :=
  (B.mask i y).isSome = true ∧ B.counter i y = none

def certify (h : ∀ i, B.checkState d i = true) : Patrol d S where
  mask := B.mask
  exit := B.leaves
  secure i := secure_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h i)).1).1
  idle i := by
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h i)).1).2
    unfold checkIdle at ok
    obtain ⟨j,x,y⟩ := B.waitMove i
    obtain ⟨vacant,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pc,z,k⟩ := transfer_sound valid
    exact ⟨_,_,_,_,z,of_decide_eq_true vacant,k rfl⟩
  meet i y known cont := by
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (h i)).2 y (mem_squares _)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp known
    have nonempty : B.counter i y ≠ none := fun empty ↦ cont ⟨known,empty⟩
    obtain ⟨⟨j,x⟩,choice⟩ := Option.ne_none_iff_exists'.mp nonempty
    simp only [checkLanding,hv,choice] at ok
    obtain ⟨pc,z,_⟩ := transfer_sound ok
    exact ⟨_,_,_,z⟩
  marked i y leave := by
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (h i)).2 y (mem_squares _)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp leave.1
    simp only [checkLanding,hv,leave.2] at ok
    obtain ⟨pc,rfl⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,hv⟩

end Book
end Chess.Cover
