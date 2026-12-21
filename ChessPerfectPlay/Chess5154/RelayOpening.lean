module

public import ChessPerfectPlay.Chess5154.Relay
public import ChessPerfectPlay.Chess5154.HalfMove

@[expose] public section

/-!
# An obstruction after the opening

The initial moves always transmit. Even with the restriction to a home
half, one of the two initial kingward knight moves remains available
on White's next turn. A terminal layer has positive depth.
-/

namespace Chess.Relay

open Tandem Median Opening

def free : Filter := ⟨fun _ _ ↦ True,fun _ _ _ ↦ True⟩
def home : Filter := ⟨fun _ a ↦ Low a.dst,fun _ _ b ↦ Low b.dst⟩

theorem low_first {a : Ply} (ha : a ∈ white) : Low a.dst := by
  unfold white at ha
  unfold Low
  fin_cases ha <;> decide

def nc3 : Ply := ⟨⟨1,0⟩,⟨2,2⟩,none⟩
def nf3 : Ply := ⟨⟨6,0⟩,⟨5,2⟩,none⟩

set_option maxHeartbeats 10000000 in
theorem after_first {a b : Ply} (ha : a ∈ white) (hb : b ∈ white) :
    Ready home (next .initial a b) := by
  have both : (white.all fun u ↦ white.all fun v ↦
      Exec.legal (pair u (Mirror.mv v)) nc3 || Exec.legal (pair u (Mirror.mv v)) nf3) =
      true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp both a ha) b hb
  simp only [Bool.or_eq_true, Exec.legal_iff, pair, Exec.play_eq] at h
  rcases h with h|h
  · exact ⟨nc3,h,by change (2 : ℕ) ≤ 3; decide⟩
  exact ⟨nf3,h,by change (2 : ℕ) ≤ 3; decide⟩

theorem unblocked {F : Filter} (won : Wins .black) (first : Ready F .initial)
    (adm : ∀ a ∈ white, F.input .initial a)
    (transmit : ∀ a ∈ white, ∀ b ∈ white,
      F.reply .initial a b ∧ Ready F (next .initial a b)) : ¬Cut F 0 := by
  intro cut
  obtain ⟨g,a,⟨rfl,ha⟩,stuck⟩ :=
    cut (fun g a ↦ g = Game.initial ∧ a ∈ white) ⟨_,nc3,rfl,by decide⟩
  have leg := (first_iff a).mpr ha
  obtain ⟨b,t⟩ := (Tandem.first won).respond leg
  have hb : b ∈ white := by
    have e := Tempo.back ((reply_iff ha _).mp t.1.2)
    rwa [Mirror.mv_mv] at e
  obtain ⟨allowed,ready⟩ := transmit a ha b hb
  exact stuck _ _ (.start won first) ⟨⟨leg,adm _ ha⟩,t,allowed,ready⟩ ⟨rfl,hb⟩

theorem first_home : Ready home .initial :=
  ⟨nc3,(first_iff nc3).mpr (by decide),low_first (a := nc3) (by decide)⟩

theorem start_home (won : Wins .black) : ¬Cut home 0 :=
  unblocked won first_home (fun _ ha ↦ low_first ha)
    (fun _ ha _ hb ↦ ⟨low_first hb,after_first ha hb⟩)

theorem first_free : Ready free .initial := by
  obtain ⟨m,h⟩ := first_home
  exact ⟨m,h.1,trivial⟩

theorem start_free (won : Wins .black) : ¬Cut free 0 :=
  unblocked won first_free (fun _ _ ↦ trivial) fun _ ha _ hb ↦ by
    obtain ⟨m,h⟩ := after_first ha hb
    exact ⟨trivial,m,h.1,trivial⟩

variable {n : ℕ} {g h : Game} {a b : Ply} {F : Filter}

theorem BoardAt.actions (w : BoardAt F n g) (ab : Answers g a b) :
    IsLegalAction g (.play a) ∧ IsLegalAction (g.play a) (.play (Mirror.mv b)) := by
  have alive := w.won.live fun hm ↦ hm.2 ⟨_,ab.1.1⟩
  have after := w.won.reply (by rw [w.player]; decide) ab.1.1
  exact ⟨⟨alive,ab.1.1⟩, after.live (fun hm ↦ hm.2 ⟨_,ab.1.2⟩),ab.1.2⟩

theorem BoardAt.answer (w : BoardAt F n g) (legal : IsLegalPly g.current a) :
    ∃ b, Answers g a b := by
  have after := w.won.reply (by rw [w.player]; decide) legal
  obtain ⟨m,leg,nextWin⟩ := after.choose (congrArg Color.other w.player)
  refine ⟨Mirror.mv m,⟨legal,?_⟩,?_⟩
  · rw [Mirror.mv_mv]; exact leg.2
  rw [next,Mirror.mv_mv]; exact nextWin

theorem break_free (won : Wins .black) :
    ∃ n g h a, 0 < n ∧ Edge free n g h ∧ OnRow free n h ∧ Cut free n ∧
      IsLegalPly g.current a ∧ (∃ b, Answers g a b) ∧
      ∀ b, Answers g a b → IsCheckmate (next g a b).current ∨ ¬IsLegalPly h.current b := by
  obtain ⟨n,r,c⟩ := last won first_free
  have pos : 0 < n := Nat.pos_of_ne_zero fun e ↦ start_free won (e ▸ c)
  obtain ⟨u,m,onrow,legal,stuck⟩ := blocked r c
  obtain ⟨v,hv,e⟩ := onrow.more
  refine ⟨n,u,v,m,pos,e,hv,c,legal.1,onrow.board.answer legal.1,?_⟩
  intro b reply
  by_cases no : HasLegalPly (next u m b).current
  · obtain ⟨z,hz⟩ := no
    exact .inr fun leg ↦ stuck v hv e b ⟨legal,reply,trivial,z,hz,trivial⟩ ⟨leg,trivial⟩
  exact .inl (reply.2.terminal fun l ↦ no l.hasMove).1

end Chess.Relay
