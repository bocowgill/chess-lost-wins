module

public import ChessPerfectPlay.Chess5154.PawnSpace
public import ChessPerfectPlay.Chess5154.WingFresh

@[expose] public section

/-!
# Sharp time budget for a sequence of full-army positions
-/

namespace Chess.Small.Wing.Run

def Full (g : Game) := ∀ c, Roster.count c g.current.board = 16

/-- All the positions, including the endpoint, are reachable, live and have both
full armies. The predicate places additional conditions at each decision point. -/
structure Point (P : Game → Prop) (g : Game) : Prop where
  path : Reachable g
  live : Live g
  full : Full g
  test : P g

inductive Chain (P : Game → Prop) : Game → ℕ → Game → Prop
  | done {g} : Point P g → Chain P g 0 g
  | move {g m n u} : Point P g → IsLegalPly g.current m →
      Chain P (g.play m) n u → Chain P g (n+1) u

variable {g u v : Game} {P Q : Game → Prop} {n k : ℕ} {a : Rows}

theorem Chain.first (path : Chain P g n u) : Point P g := by cases path <;> assumption

theorem Chain.last (path : Chain P g n u) : Point P u := by
  induction path <;> assumption

theorem Chain.map (path : Chain P g n u) (sub : ∀ x, Point P x → Q x) : Chain Q g n u := by
  have pt (x) (h : Point P x) : Point Q x := ⟨h.path,h.live,h.full,sub x h⟩
  induction path with
  | done h => exact .done (pt _ h)
  | move h l _ ih => exact .move (pt _ h) l ih

theorem Chain.append (first : Chain P g n u) (more : Chain P u k v) :
    Chain P g (n+k) v := by
  induction first with
  | done h => simpa using more
  | move h l _ ih => rw [Nat.succ_add]; exact .move h l (ih more)

theorem noLoss {m : Ply} (full : Full g) (leg : IsLegalPly g.current m)
    (next : Full (g.play m)) : ¬ IsCapture g.current m := by
  intro yes
  have := Roster.captured leg yes
  change Roster.count g.current.turn.other (g.play m).current.board + 1 = _ at this
  rw [next,full] at this
  contradiction

theorem Chain.limit (path : Chain P g n u) (pair : Paired a g.current.board) :
    g.current.halfmoveClock + n < 150 * (space a + 1) := by
  induction path generalizing a with
  | done h => have := h.live.clock; omega
  | @move g m n u h leg tail ih =>
    have free := noLoss h.full leg tail.first.full
    by_cases loss : Resets g.current m
    · obtain ⟨⟨c,k⟩,s,pawn⟩ := loss.resolve_right free
      change k = .pawn at pawn
      subst k
      obtain ⟨next,lt⟩ := pair.advance leg free s
      have := ih next
      have := h.live.clock
      omega
    · obtain ⟨w,s,_⟩ := leg.1
      have np : w.kind ≠ .pawn := fun pawn ↦ loss (.inl ⟨w,s,pawn⟩)
      have t := ih (pair.idle leg free s np)
      change (applyPly g.current m).halfmoveClock + _ < _ at t
      rw [clock_succ loss] at t
      omega

def rows : Rows
  | .white,i => if i.val ≤ 3 then 3 else if i.val = 4 then 2 else 1
  | .black,i => if i.val ≤ 3 then 4 else if i.val = 4 then 5 else 6

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000

theorem pawnFile : Paired rows here.current.board := by
  have ok : (Exec.squares.all fun x ↦ decide
      ((here.current.board x = some ⟨.white,.pawn⟩ ↔ x.rank = rows .white x.file) ∧
       (here.current.board x = some ⟨.black,.pawn⟩ ↔ x.rank = rows .black x.file))) = true :=
    by decide +kernel
  simp only [List.all_eq_true,Exec.mem_squares,true_implies,decide_eq_true_eq] at ok
  exact ⟨fun x c ↦ by cases c; exact (ok x).1; exact (ok x).2,by decide⟩

theorem bound (path : Chain P here n u) : n ≤ 2247 := by
  have h := path.limit pawnFile
  rw [time,show space rows = 14 by decide] at h
  omega

def homes : Rows
  | .white,_ => 1
  | .black,_ => 6

theorem initialPair : Paired homes initialBoard := by
  have check (c : Color) : ∀ x : Square,
      initialBoard x = some ⟨c,.pawn⟩ ↔ x.rank = homes c x.file := by cases c <;> decide +kernel
  exact ⟨fun x c ↦ check c x,by decide⟩

theorem globalBound (path : Chain P .initial n u) : n ≤ 4949 := by
  have t := path.limit initialPair
  rw [show space homes = 32 by decide] at t
  omega

end Chess.Small.Wing.Run
