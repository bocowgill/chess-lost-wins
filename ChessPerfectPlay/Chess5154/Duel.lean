module

public import ChessPerfectPlay.Chess5154.Arena

@[expose] public section

/-!
# The two attacks meet

As long as two winning moves stay in their respective halves, the only
obstruction to playing both orders is an actual failed king-safety
test, possibly on one of the extra castling squares.
-/

namespace Chess.Initiative

open Mirror Median Relay

variable {c : Color} {g h : Game} {a b : Ply} {p q : Position}

noncomputable def run (c : Color) (g : Game) (a b : Ply) :=
  (g.play (send c a)).play (send c.other b)

theorem again (c : Color) (g : Game) (a b : Ply) :
    orient c (run c g a b).current = rotated (rotated (orient c g.current) a) b := by
  rw [←after,←after,Color.other_other]; rfl

def Transmit (p : Position) (a b : Ply) :=
  IsLegalPly p a ∧ Low a.dst ∧ IsLegalPly (rotated p a) b ∧ Low b.dst

def Clash (p q : Position) (a b : Ply) :=
  ¬Low a.dst ∨ ¬Low b.dst ∨ Hazard (rotated p a) b ∨ Hazard (rotated q b) a

theorem pass (f : Field p) (j : Field q) (z : Between p q)
    (la : IsLegalPly p a) (lb : IsLegalPly q b) (low : Low a.dst)
    (other : Low b.dst) (safe : ¬Hazard (rotated p a) b) : Transmit p a b := by
  obtain ⟨_,i,_⟩ := interior f.turn f.separated la.1 low
  have t := f.rotate la low
  have matchUp := (aligned i).trans z.1
  exact ⟨la,low,matchUp.symm.transplant j.turn t.turn j.separated t.separated lb other safe,other⟩

theorem half (f : Field p) (j : Field q) (z : Between p q)
    (ab : Transmit p a b) (ba : Transmit q b a) :
    Alike (pos (rotated (rotated p a) b)) (rotated (rotated q b) a) := by
  obtain ⟨_,i,_⟩ := interior f.turn f.separated ab.1.1 ab.2.1
  have middle := f.rotate ab.1 ab.2.1
  obtain ⟨_,k,_⟩ := interior middle.turn middle.separated ab.2.2.1.1 ab.2.2.2
  have near := (aligned i).trans z.1
  have updated := near.update k (near.copy j.separated k)
  have late := j.rotate ba.1 ba.2.1
  obtain ⟨_,u,_⟩ := interior late.turn late.separated ba.2.2.1.1 ba.2.2.2
  have far := aligned u
  rw [show pos (rotated q b) = applyPly q b by rw [rotated,pos_pos]] at far
  rw [rotated,pos_pos]
  exact updated.trans far.symm

theorem Attack.proceed (w : Attack c g) (ch : Choice c g a)
    (tr : Transmit (orient c g.current) a b) : Attack c (run c g a b) := by
  have mid := w.toArmy.advance w.live (a := a) ⟨tr.1,tr.2.1⟩
  have go : Home c.other (g.play (send c a)) b := by
    refine ⟨?_,tr.2.2.2⟩
    have yes := tr.2.2.1
    rw [←after] at yes
    exact yes
  have leg := legal.mpr go.1
  have alive := ch.2.live (fun mate ↦ mate.2 ⟨_,leg⟩)
  have finish := mid.advance alive go
  rw [Color.other_other] at finish
  exact ⟨finish,ch.2.reply (by rw [mid.onMove]; exact c.other_ne) leg⟩

theorem Contest.step (t : Contest c g h) (m : Choice c g a) (n : Choice c h b)
    (safe : ¬Clash (orient c g.current) (orient c h.current) a b) :
    Contest c (run c g a b) (run c h b a) := by
  unfold Clash at safe
  push Not at safe
  have f := t.left.field
  have j := t.right.field
  have z := t.matchUp
  have la := legal.mp m.1.2
  have lb := legal.mp n.1.2
  have l := pass f j z la lb safe.1 safe.2.1 safe.2.2.1
  have r := pass j f z.flip lb la safe.2.1 safe.1 safe.2.2.2
  refine ⟨t.left.proceed m l,t.right.proceed n r,?_⟩
  rw [again,again]
  exact ⟨half f j z l r,half j f z.flip r l⟩

end Chess.Initiative
