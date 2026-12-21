module

public import ChessPerfectPlay.Chess5154.Synchronize

@[expose] public section

/-!
# Checking the early board conditions once per pair

The test only checks placement and legality of the intervening reply.
It does not enumerate White's second moves. Their transfer is a
geometric theorem, including in cases where such a move gives check.
-/

namespace Chess.Tempo

open Opening Mirror Exec

instance (s : Square) : Decidable (central s) := by unfold central; infer_instance
instance (s : Square) (k : PieceKind) : Decidable (near s k) := by
  cases k <;> simp only [near] <;> infer_instance
instance (s : Square) (k : PieceKind) : Decidable (far s k) := by
  cases k <;> simp only [far] <;> infer_instance

def testFile (b : Board) (f : BoardIndex) (r t : ℕ) : Bool :=
  indices.any fun i ↦ decide (r ≤ i.val ∧ i.val ≤ t ∧ b ⟨f,i⟩ ≠ none)

def nearTest (b : Board) : Bool :=
  (squares.all fun s ↦ (b s).all fun pc ↦ decide (pc.color = .white → near s pc.kind)) &&
  (indices.all fun f ↦ testFile b f 1 3) &&
  ([CastleSide.kingside,.queenside].all fun side ↦
    decide (b (castleKingTransit .white side) ≠ none))

def farTest (b : Board) : Bool :=
  (squares.all fun s ↦ (b s).all fun pc ↦ decide (pc.color = .black → far s pc.kind)) &&
  (indices.all fun f ↦ testFile b f 4 6)

theorem near_ok {b : Board} (h : nearTest b) : NearSide b := by
  simp only [nearTest,testFile,List.all_eq_true,List.any_eq_true,Option.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨fun s k on ↦ h.1.1 s (mem_squares _) _ on rfl,?_,?_⟩
  · intro f
    obtain ⟨r,_,a⟩ := h.1.2 f (mem_indices _)
    exact ⟨r,a⟩
  exact fun side ↦ h.2 side (by cases side <;> decide)

theorem far_ok {b : Board} (h : farTest b) : FarSide b := by
  simp only [farTest,testFile,List.all_eq_true,List.any_eq_true,Option.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨fun s k on ↦ h.1 s (mem_squares _) _ on rfl,?_⟩
  intro f
  obtain ⟨r,_,a⟩ := h.2 f (mem_indices _)
  exact ⟨r,a⟩

def earlyTest (f : BoardIndex) (p q : Position) : Bool :=
  decide (p.board (backSq f) = some blackPawn ∧ p.board (midSq f) = none ∧
    q.board (backSq f) = none ∧ q.board (midSq f) = some blackPawn ∧
    p.turn = q.turn ∧ p.castlingRights = q.castlingRights ∧ q.turn = .white) &&
  (squares.all fun x ↦ decide (x ≠ backSq f → x ≠ midSq f → p.board x = q.board x)) &&
  nearTest q.board && farTest p.board &&
  (p.enPassantTarget.all fun x ↦ decide (x.rank.val = 5)) &&
  (q.enPassantTarget.all fun x ↦ decide (x.rank.val = 5))

theorem early_ok {f : BoardIndex} {p q : Position} (h : earlyTest f p q) : Early f p q := by
  simp only [earlyTest,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨atHome,gap,empty,first,turn,rights,col⟩,same⟩,w⟩,b⟩,lp⟩,rp⟩ := h
  exact ⟨⟨atHome,gap,empty,first,fun s ↦ same s (mem_squares _),turn,rights⟩,
    col,near_ok w,far_ok b,lp,rp⟩

def apartFile (f : BoardIndex) (x : Ply) : Bool :=
  decide (x.src ≠ backSq f ∧ x.dst ≠ midSq f)

def reflected (f : BoardIndex) (a : Ply) : Position :=
  pos (pair (one f) (mv a))

def trial (f : BoardIndex) (a x : Ply) : Bool :=
  !(apartFile f x) ||
    (legal (reflected f a) x && earlyTest f (pair a x) (play (reflected f a) x))

def sheet (f : BoardIndex) : Bool :=
  white.all (fun a ↦ black.all (trial f a))

end Chess.Tempo
