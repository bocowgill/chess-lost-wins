module

public import ChessPerfectPlay.Chess5154.DuelPath

@[expose] public section

/-!
# Continue through interactions whenever the two orders still agree

In this version allow every kind of legal move. Stop at two real
opposing wins where no pair of winning moves can be answered in
the opposite order with the same arrangement and castling rights.
-/

namespace Chess.Initiative

open Mirror

structure Mover (c : Color) (g : Game) : Prop where
  reach : Reachable g
  turn : g.current.turn = c
  win : WinsFrom c g

structure Opposed (c : Color) (g h : Game) : Prop where
  left : Mover c g
  right : Mover c h
  face : Tandem.Facing g h

variable {c : Color} {g h : Game} {a b : Ply}

theorem Attack.mover (w : Attack c g) : Mover c g := ⟨w.full.reachable,w.onMove,w.win⟩
theorem Contest.pair (t : Contest c g h) : Opposed c g h :=
  ⟨t.left.mover,t.right.mover,t.facing⟩

theorem Mover.choose (u : Mover c g) : ∃ a, Choice c g a := by
  obtain ⟨m,act,win⟩ := u.win.choose u.turn
  exact ⟨send c m,by rw [Choice,twice]; exact ⟨act,win⟩⟩

def swap (c : Color) : Rule := fun g h a b ↦
  IsLegalPly (g.play (send c a)).current (send c.other b) ∧
  IsLegalPly (h.play (send c b)).current (send c.other a) ∧
  Tandem.Facing (run c g a b) (run c h b a)

theorem Mover.go (u : Mover c g) (ch : Choice c g a)
    (next : IsLegalPly (g.play (send c a)).current (send c.other b)) :
    Mover c (run c g a b) := by
  have t : (g.play (send c a)).current.turn = c.other := congrArg Color.other u.turn
  have live := ch.2.live fun mate ↦ mate.2 ⟨_,next⟩
  exact ⟨(u.reach.play ch.1).play ⟨live,next⟩,(congrArg Color.other t).trans (Color.other_other _),
    ch.2.reply (by rw [t]; exact c.other_ne) next⟩

theorem Opposed.step (s : Opposed c g h) (m : Choice c g a) (n : Choice c h b)
    (good : swap c g h a b) : Opposed c (run c g a b) (run c h b a) :=
  ⟨s.left.go m good.1,s.right.go n good.2.1,good.2.2⟩

theorem Opposed.exhaust (t : Opposed c g h) :
    ∃ i j, Along c (swap c) g h i j ∧ Opposed c i j ∧ Trapped c (swap c) i j :=
  Along.chase .start t (fun _ _ s ↦ s.left.reach) (fun _ _ _ _ s m n ok ↦ s.step m n ok)

theorem opening_swap (m : Choice .white .initial a) (n : Choice .white .initial b) :
    swap .white .initial .initial a b := by
  have q := Tandem.opening ((Opening.first_iff a).mp m.1.2) ((Opening.first_iff b).mp n.1.2)
  exact ⟨q.1.2,q.2.1.2,q.2.2⟩

/-- With real Black to move the lengths differ by two, but all
current armies and castling rights still match exactly. -/
theorem conflict (yes : Wins c) :
    ∃ g h i j, Seed c g h ∧ Along c (swap c) g h i j ∧ Opposed c i j ∧
      Trapped c (swap c) i j ∧ 0 < i.previous.length := by
  obtain ⟨g,h,seed⟩ := seeded yes
  obtain ⟨i,j,path,pair,stop⟩ := (seed.start yes).pair.exhaust
  refine ⟨g,h,i,j,seed,path,pair,stop,?_⟩
  cases path with
  | start =>
    cases seed with
    | first =>
      obtain ⟨a,w⟩ := pair.left.choose
      exact (stop a a w w (opening_swap w w)).elim
    | knight => exact Nat.succ_pos _
  | step => exact Nat.succ_pos _

end Chess.Initiative
