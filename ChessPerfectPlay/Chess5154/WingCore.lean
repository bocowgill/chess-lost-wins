module

public import ChessPerfectPlay.Chess5154.WingRule
public import ChessPerfectPlay.Chess5154.Silver
public import ChessPerfectPlay.Chess5154.Choice
public import ChessPerfectPlay.Chess5154.Roster

@[expose] public section

/-!
# A single 4×4 script for either player on a full-size board
-/

namespace Chess.Small.Wing

open Script.Blind

/-- An unchanged left wing. The other half can be filled in separately. -/
def fixed : Board := fun s ↦
  if In s then
    match s.rank.val with
    | 0 => if s.file = 1 ∨ s.file = 2 then some ⟨.black,.bishop⟩ else none
    | 2 => Silver.rank .white s.file
    | 3 => some ⟨.white,.pawn⟩
    | 4 => some ⟨.black,.pawn⟩
    | 5 => Silver.rank .black s.file
    | 7 => if s.file = 1 ∨ s.file = 2 then some ⟨.white,.bishop⟩ else none
    | _ => none
  else none

def model (d : Color) : Position := ⟨fixed,d,⟨false,false,false,false⟩,none,0⟩

def down (x : Square) : Square := ⟨x.file,x.rank - 1⟩
def relocate (m : Ply) : Ply := ⟨down m.src,down m.dst,m.promotion⟩
def aim (d : Color) (m : Ply) : Ply :=
  if d = .white then relocate m else Mirror.mv (relocate m)

def capture (d : Color) := aim d Silver.first
def tail (d : Color) := [Silver.second,Silver.third,Silver.fourth].map (aim d)
def attack (d : Color) : Script := put (Silver.moves4.map (aim d)) .stop

structure Core (p : Position) : Prop where
  same : Same fixed p.board
  reserve : Reserve p.board
  flag : ∀ s, In s → p.enPassantTarget ≠ some s

variable {p : Position} {g : Game}

theorem Core.cover (c : Core p) : Display (model p.turn) p :=
  ⟨c.same,fun s out ↦ by simp [model,fixed,out],c.reserve,rfl,c.flag,rfl⟩

set_option maxRecDepth 15000
set_option maxHeartbeats 15000000

theorem checked (d : Color) :
    inspect (Silver.moves4.map (aim d)) (model d) = true := by cases d <;> decide +kernel

theorem Core.plan (c : Core p) :
    Script.run eight (attack p.turn) p (capture p.turn) = true :=
  applies _ c.cover (checked p.turn)

theorem Core.fast (c : Core p) : MateBy orthodox p.turn 4 p := by
  have v := Script.sound (c := p.turn) rfl c.plan
  have n (d) : (attack d).height = 4 := by cases d <;> rfl
  rwa [n] at v

theorem Core.opening (c : Core p) :
    IsLegalPly p (capture p.turn) ∧ IsCapture p (capture p.turn) ∧
      MateBy orthodox p.turn 3 (applyPly p (capture p.turn)) := by
  have h := c.plan
  change (eight.ok p (capture p.turn) &&
    Script.test eight (put (tail p.turn) .stop) (Exec.play p (capture p.turn))) = true at h
  rw [Bool.and_eq_true,eight.correct,Exec.play_eq] at h
  refine ⟨h.1,.inl ?_,?_⟩
  · have on (d) : In (capture d).dst := by cases d <;> decide
    rw [c.same _ (on _)]
    cases p.turn <;> decide
  · have t : (applyPly p (capture p.turn)).turn ≠ p.turn := by
      change p.turn.other ≠ p.turn
      cases p.turn <;> decide
    have ans := Script.force t h.2
    rw [size] at ans
    simpa [tail] using ans

theorem Core.urgent (c : Core p) : Threat p.turn (applyPly p (capture p.turn)) := by
  have clk := clock_zero (show Resets p (capture p.turn) from .inr c.opening.2.1)
  apply c.opening.2.2.orthodox_threat
  rw [clk]
  split <;> decide

theorem Core.possible (c : Core p) : HasLegalPly p ∧ ¬IsDeadPosition p :=
  ⟨⟨_,c.opening.1⟩,before_not_dead c.opening.1 c.urgent.not_dead⟩

theorem Core.wins (c : Core g.current) (r : Reachable g) (active : Live g) :
    WinsFrom g.current.turn g := by
  have ok : IsLegalAction g (.play (capture g.current.turn)) := ⟨active,c.opening.1⟩
  have reset : (g.play (capture g.current.turn)).current.halfmoveClock = 0 :=
    clock_zero (.inr c.opening.2.1)
  exact History.attack r rfl ok ((wins_after_reset (r.play ok) reset).mpr c.urgent)

def matchCore (q : Position) :=
  Exec.squares.all fun s ↦
    if In s then decide (q.board s = fixed s ∧ q.enPassantTarget ≠ some s)
    else (q.board s).all fun v ↦ decide (Minor s v)

theorem core (ok : matchCore p) : Core p := by
  simp only [matchCore,List.all_eq_true,Exec.mem_squares,true_implies] at ok
  have inb (s) (i : In s) : p.board s = fixed s ∧ p.enPassantTarget ≠ some s := by
    simpa only [ite_eq_left i,decide_eq_true_eq] using ok s
  refine ⟨fun s i ↦ (inb s i).1,?_,fun s i ↦ (inb s i).2⟩
  intro s out v h
  simpa only [ite_eq_right out,h,Option.all_some,decide_eq_true_eq] using ok s

end Chess.Small.Wing
