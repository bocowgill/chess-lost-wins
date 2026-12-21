module

public import ChessPerfectPlay.Chess5154.MirrorPlay
public import ChessPerfectPlay.Chess5154.Replies

@[expose] public section

/-!
# Transposition by splitting a pawn push

After a single step, any Black opening, and completion of the push,
the position has the same repetition key and clock as the reflected
opening followed by a double push. The raw en-passant fields differ.
-/

namespace Chess

namespace Exec

/-- No possible ordinary en-passant origin. This sufficient test
can succeed even if the raw target field is set. -/
def dry (p : Position) : Bool := p.enPassantTarget.all fun y ↦
  squares.all fun x ↦ decide (p.board x = some ⟨p.turn,.pawn⟩ → rankDistance x y ≠ 1)

theorem dry_no {p : Position} (h : dry p) (m : Ply)
    (ep : IsLegalPly p m ∧ ∃ v, p.board m.src = some v ∧ IsEnPassant p v m) : False := by
  obtain ⟨⟨⟨u,src,col,_⟩,_⟩,v,on,kind,⟨_,dist⟩,target,_⟩ := ep
  obtain rfl := Option.some.inj (src.symm.trans on)
  have he : u = ⟨p.turn,.pawn⟩ := by
    cases u
    simp only at col kind
    subst_vars
    rfl
  simp only [dry,target,Option.all_some,List.all_eq_true,decide_eq_true_eq] at h
  apply h m.src (mem_squares _) (he ▸ src)
  unfold rankDistance Nat.dist
  cases k : u.color <;> rw [k] at dist <;> simp only at dist <;> omega

def sameDry (p q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.castlingRights = q.castlingRights ∧
    p.halfmoveClock = q.halfmoveClock) && dry p && dry q &&
  squares.all fun s ↦ decide (p.board s = q.board s)

theorem sameDry_sound {p q : Position} (h : sameDry p q) :
    SamePosition p q ∧ p.halfmoveClock = q.halfmoveClock := by
  simp only [sameDry,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨turn,cr,k⟩,hp⟩,hq⟩,bd⟩ := h
  exact ⟨⟨fun s ↦ bd s (mem_squares _),turn,cr,fun m ↦
    ⟨fun h ↦ (dry_no hp m h).elim,fun h ↦ (dry_no hq m h).elim⟩⟩,k⟩

end Exec

namespace Tempo

open Exec Opening Mirror

/-- Each file gives a candidate two-turn White opening and a matching
one-turn Black reply. -/
def one (f : BoardIndex) : Ply := ⟨⟨f,1⟩,⟨f,2⟩,none⟩
def two (f : BoardIndex) : Ply := ⟨⟨f,2⟩,⟨f,3⟩,none⟩
def push (f : BoardIndex) : Ply := ⟨⟨f,6⟩,⟨f,4⟩,none⟩

def direct (f : BoardIndex) (a : Ply) : Position := pair a (push f)
def delayed (f : BoardIndex) (a : Ply) : Position := play (pair (one f) (mv a)) (two f)

theorem one_mem (f : BoardIndex) : one f ∈ white := by fin_cases f <;> decide
theorem push_mem (f : BoardIndex) : push f ∈ black := by fin_cases f <;> decide
theorem reflect {a : Ply} (h : a ∈ white) : mv a ∈ black := by
  unfold white at h
  fin_cases h <;> decide
theorem back {b : Ply} (h : b ∈ black) : mv b ∈ white := by
  unfold black at h
  fin_cases h <;> decide

def forFile (f : BoardIndex) : Bool :=
  white.all fun a ↦
    legal (pair (one f) (mv a)) (two f) &&
    sameDry (delayed f a) (pos (direct f a)) &&
    decide ((delayed f a).enPassantTarget = none ∧
       (pos (direct f a)).enPassantTarget = some ⟨f,2⟩)

set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

theorem pairs (f : BoardIndex) : forFile f = true := by
  fin_cases f <;> decide +kernel

theorem matching (f : BoardIndex) {a : Ply} (ha : a ∈ white) :
    IsLegalPly (pair (one f) (mv a)) (two f) ∧
    SamePosition (delayed f a) (pos (direct f a)) ∧
    (delayed f a).halfmoveClock = (pos (direct f a)).halfmoveClock ∧
    (delayed f a).enPassantTarget ≠ (pos (direct f a)).enPassantTarget := by
  have k := List.all_eq_true.mp (pairs f) a ha
  simp only [Bool.and_eq_true,legal_iff,decide_eq_true_eq] at k
  obtain ⟨eq,clock⟩ := sameDry_sound k.1.2
  exact ⟨k.1.1,eq,clock,by rw [k.2.1,k.2.2]; simp⟩

end Tempo
end Chess
