module

public import ChessPerfectPlay.Chess5154.Battery
public import ChessPerfectPlay.Chess5154.Opening

@[expose] public section

/-!
# Entering the two-state defense

The opening computation ends with the placement of the second knight.
Both knights can be developed against every legal opposition. A bishop
on h6 is itself taken by the knight's arrival.
-/

namespace Chess.Battery

open Cover Exec

def first (d : Color) : Ply := ⟨cell d 1 7,cell d 2 5,none⟩
def second (d : Color) : Ply := ⟨cell d 6 7,cell d 7 5,none⟩

def ready (d : Color) (p : Position) : Bool :=
  p.enPassantTarget.isNone &&
  (squares.all fun s ↦ decide (p.board s = some ⟨d,.king⟩ → s = kingHome d)) &&
  (squares.all fun s ↦ (guard d false s).all fun v ↦ decide (p.board s = v))

theorem ready_ok {d : Color} {p : Position} (h : ready d p) :
    ReadyAt d (guard d false) p := by
  simp only [ready,Bool.and_eq_true,Option.isNone_iff_eq_none,
    List.all_eq_true,Option.all_eq_true,decide_eq_true_eq] at h
  exact ⟨fun s ↦ h.1.2 s (mem_squares _),fun s ↦ h.2 s (mem_squares _),h.1.1⟩

def secondTest (d : Color) (p : Position) : Bool :=
  p.enPassantTarget.isNone && (moves p).all fun a ↦
    let q := play p a
    let m := second d
    (p.board a.dst).isNone && a.promotion.isNone &&
    legal q m && (decide (m.dst = a.dst) || (q.board m.dst).isNone) &&
    ready d (play q m)

def firstTest (d : Color) (p : Position) : Bool :=
  legal p (first d) && (p.board (first d).dst).isNone &&
  secondTest d (play p (first d))

def blackTest (a : Ply) : Bool :=
  (initialPosition.board a.dst).isNone && a.promotion.isNone &&
  firstTest .black (play initialPosition a)

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem fromWhite : firstTest .white initialPosition = true := by decide +kernel

theorem fromBlack : ∀ a ∈ Opening.white, blackTest a = true := by
  intro a ha
  unfold Opening.white at ha
  fin_cases ha <;> decide +kernel

end Chess.Battery
