module

public import ChessPerfectPlay.Chess5154.Battery

@[expose] public section

/-!
# All legal opposing moves from a full battery

A quiet reply keeps the formation. An intrusion gives a legal capture
of the man that moved. Neither branch needs any information about the
pieces in the remainder of the board.
-/

namespace Chess.Battery

open Cover Exec

def Back (d : Color) (p : Position) := ∃ r, ReadyAt d (guard d r) p

variable {d : Color} {r : Bool} {p : Position} {a m : Ply} {t : Mask} {o : Option Square}

theorem no_take {x y : Square} {pc : Piece} (h : p.board x = some pc)
    (k : pc.kind ≠ .pawn) (empty : p.board y = none) :
    ¬IsCapture p ⟨x,y,none⟩ := by
  simp [IsCapture,h,empty,IsEnPassant,k]

theorem no_contact (live : ReadyAt d t p) (size : Roster.count d (fun s ↦ (t s).join) = 16)
    (full : Roster.count d p.board = 16)
    (turn : p.turn = d.other) (ha : IsLegalPly p a) (away : t a.dst = none) :
    ¬IsCapture p a := by
  rintro (h | ⟨v,_,_,_,ep,_⟩)
  · obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp h
    have ok := ha.1.choose_spec.2.2.2.1
    simp only [DestinationAllowed,hv,turn,Color.other_other] at ok
    have marked := Roster.detect live.fit (size.trans full.symm) hv ok.1
    rw [away] at marked
    cases marked
  rw [live.ep] at ep
  cases ep

theorem answer (turn : p.turn = d.other) (state : ReadyAt d t p)
    (secure : Secure d t) (ha : IsLegalPly p a) (watch : t a.dst ≠ none)
    (ok : landing t d a.dst o = true) :
    ∃ x, o = some x ∧ IsLegalPly (applyPly p a) ⟨x,a.dst,none⟩ := by
  have notD := turn.trans_ne (apart _)
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp watch
  have fit := state.fit.after secure.localPieces notD state.ep ha.1
  have ht : p.turn.other = d := by rw [turn,Color.other_other]
  cases o with
  | none =>
    simp only [landing,hv,Option.any_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pc,rfl,alt⟩ := ok
    have marked := state.fit _ _ hv
    rcases alt with king | box
    · have hd := ha.1.choose_spec.2.2.2.1
      simp [DestinationAllowed,marked,king] at hd
    exact (blocked_impossible state.fit secure.localPieces notD ha.1
      (by simp [marked]) box).elim
  | some x =>
    simp only [landing,hv,Option.any_eq_true,Bool.and_eq_true] at ok
    obtain ⟨pc,_,test,check⟩ := ok
    obtain ⟨v,move,_⟩ := transfer_sound test
    have usable := secure_sound check
    rw [←ht] at move usable
    exact ⟨_,rfl,(Transfer.take move usable ha (by rw [ht]; exact state.home) fit).1⟩

theorem guard_move (ht : p.turn = d.other) (state : ReadyAt d (guard d r) p)
    (full : Roster.count d p.board = 16) (ha : IsLegalPly p a) :
    a.promotion = none ∧
    ((guard d r a.dst = none ∧ ¬IsCapture p a ∧
       IsLegalPly (applyPly p a) (shuffle d r) ∧ ¬IsCapture (applyPly p a) (shuffle d r) ∧
       ReadyAt d (guard d (!r)) (applyPly (applyPly p a) (shuffle d r))) ∨
     (guard d r a.dst ≠ none ∧
       ∃ x, refute d r a.dst = some x ∧ IsLegalPly (applyPly p a) ⟨x,a.dst,none⟩)) := by
  have h := checked d r
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨guarded,entry⟩,empty,rest⟩,run⟩ := h
  have secure := secure_sound guarded
  refine ⟨noEntry_clear state.fit secure.localPieces ht ha.1 entry,?_⟩
  by_cases contact : guard d r a.dst = none
  · have notD := ht.trans_ne (apart _)
    have fit := (state.fit.after secure.localPieces notD state.ep ha.1).full contact
    have h' := checked d (!r)
    simp only [test,Bool.and_eq_true] at h'
    have next := secure_sound h'.1.1.1
    obtain ⟨pc,t,clear⟩ := transfer_sound rest
    have free := no_take (p := applyPly p a) (fit _ _ t.source) (clear rfl) (fit _ _ empty)
    have eq : (applyPly p a).turn = d := by change p.turn.other = d; rw [ht,Color.other_other]
    have home := state.home.after ha.1 notD
    have z := Transfer.wait (p := applyPly p a)
      (show Transfer (applyPly p a).turn (guard d r) (guard d (!r))
          (shuffle d r).src (shuffle d r).dst pc by rw [eq]; exact t)
      (by rw [eq]; exact next) (by rw [eq]; exact home) fit empty (clear rfl)
    rw [eq] at z
    exact .inl ⟨contact,no_contact state (size d r).1 full ht ha contact,z.1,free,z.2⟩
  exact .inr ⟨contact,answer ht state secure ha contact (run a.dst (mem_squares _))⟩

end Chess.Battery
