module

public import ChessPerfectPlay.Chess5154.Opening

@[expose] public section

/-!
# An injective index for positions

All of board, player, castling rights, raw en-passant target and
clock are retained. This is deliberately finer than the repetition
key. Equality of the indices entails equality of the positions.
-/

namespace Chess.Pack

open Exec

def unit : PieceKind → ℕ
  | .king => 0
  | .queen => 1
  | .rook => 2
  | .bishop => 3
  | .knight => 4
  | .pawn => 5

def player : Color → ℕ
  | .white => 0
  | .black => 1

def digit : Option Piece → ℕ
  | none => 0
  | some pc => (unit pc.kind * 2 + player pc.color) + 1

def rights (c : CastlingRights) : ℕ :=
  c.whiteKingside.toNat + 2 * c.whiteQueenside.toNat +
    4 * c.blackKingside.toNat + 8 * c.blackQueenside.toNat

def ep : Option Square → ℕ
  | none => 0
  | some s => s.file.val + 8 * s.rank.val + 1

def suffix (p : Position) :=
  ((p.halfmoveClock * 65 + ep p.enPassantTarget) * 16 + rights p.castlingRights) * 2 +
    player p.turn

def cells (b : Board) (tail : ℕ) : List Square → ℕ
  | [] => tail
  | x :: xs => 13 * cells b tail xs + digit (b x)

def position (p : Position) := cells p.board (suffix p) squares

theorem unit_lo (k : PieceKind) : unit k < 6 := by cases k <;> decide
theorem unit_inj : Function.Injective unit := by
  intro x y e
  cases x <;> cases y <;> first | rfl | contradiction

theorem player_lo (c : Color) : player c < 2 := by cases c <;> decide
theorem player_inj : Function.Injective player := by
  intro x y e
  cases x <;> cases y <;> first | rfl | contradiction

theorem digit_lo (p : Option Piece) : digit p < 13 := by
  rcases p with _|⟨c,k⟩
  · decide
  simp only [digit]
  have := unit_lo k
  have := player_lo c
  omega

theorem digit_inj : Function.Injective digit := by
  rintro (_|⟨a,x⟩) (_|⟨b,y⟩) e <;> simp only [digit] at e <;>
    try first | rfl | contradiction
  have := player_lo a
  have := player_lo b
  rw [unit_inj (show unit x = unit y by omega),player_inj (show player a = player b by omega)]

theorem ep_lo (s : Option Square) : ep s < 65 := by
  cases s <;> simp only [ep] <;> omega

theorem ep_inj : Function.Injective ep := by
  rintro (_|⟨f,r⟩) (_|⟨g,t⟩) e <;> simp only [ep] at e <;> try first | rfl | contradiction
  rw [show f = g from Fin.ext (by omega),show r = t from Fin.ext (by omega)]

theorem rights_lo (r : CastlingRights) : rights r < 16 := by
  rcases r with ⟨_|_,_|_,_|_,_|_⟩ <;> decide

theorem rights_inj : Function.Injective rights := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  have val (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  have inv {x y : Bool} : x.toNat = y.toNat → x = y := by cases x <;> cases y <;> decide
  simp only [rights] at eq
  have := val a; have := val b; have := val c; have := val d
  have := val e; have := val f; have := val g; have := val h
  congr 1 <;> apply inv <;> omega

theorem suffix_inj {p q : Position} (e : suffix p = suffix q) :
    p.turn = q.turn ∧ p.castlingRights = q.castlingRights ∧
      p.enPassantTarget = q.enPassantTarget ∧ p.halfmoveClock = q.halfmoveClock := by
  have := player_lo p.turn; have := player_lo q.turn
  have := rights_lo p.castlingRights; have := rights_lo q.castlingRights
  have := ep_lo p.enPassantTarget; have := ep_lo q.enPassantTarget
  unfold suffix at e
  refine ⟨player_inj ?_,rights_inj ?_,ep_inj ?_,?_⟩ <;> omega

theorem cells_inj {b d : Board} {r t : ℕ} {xs : List Square} (e : cells b r xs = cells d t xs) :
    r = t ∧ ∀ s ∈ xs, b s = d s := by
  induction xs with
  | nil => exact ⟨e,by simp⟩
  | cons x xs ih =>
    simp only [cells] at e
    have := digit_lo (b x)
    have := digit_lo (d x)
    obtain ⟨a,c⟩ := ih (by omega)
    refine ⟨a,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | tail
    · exact digit_inj (by omega)
    exact c _ tail

theorem injective : Function.Injective position := by
  intro p q eq
  obtain ⟨aux,same⟩ := cells_inj eq
  have e : p.board = q.board := funext fun x ↦ same x (mem_squares x)
  obtain ⟨t,c,ep,k⟩ := suffix_inj aux
  cases p; cases q
  simp only at e t c ep k
  subst_vars; rfl

theorem bound {p : Position} (h : p.halfmoveClock ≤ 150) : position p < 2^256 := by
  have i : suffix p < 151 * 65 * 16 * 2 := by
    have := player_lo p.turn
    have := rights_lo p.castlingRights
    have := ep_lo p.enPassantTarget
    unfold suffix
    omega
  have bits (xs : List Square) : cells p.board (suffix p) xs <
      13 ^ xs.length * (151 * 65 * 16 * 2) := by
    induction xs with
    | nil => simpa [cells] using i
    | cons x xs ih =>
      rw [List.length_cons,pow_succ',mul_assoc,cells]
      have := digit_lo (p.board x)
      omega
  exact (bits squares).trans (by decide +kernel)

end Chess.Pack
