module

public import ChessPerfectPlay.Chess5154.Roster
public import ChessPerfectPlay.Chess5154.WaitingSide

@[expose] public section

/-!
# Capture-free chess has only the space between opposite pawns to spend
-/

namespace Chess.Small.Wing.Run

open Finset

abbrev Rows := Color → BoardIndex → BoardIndex

variable {a : Rows} {p : Position} {m : Ply} {b : Board} {c d : Color} {x : Square}

structure Paired (a : Rows) (b : Board) : Prop where
  on : ∀ s d, b s = some ⟨d,.pawn⟩ ↔ s.rank = a d s.file
  gap : ∀ i, a .white i < a .black i

def width (a : Rows) (i : BoardIndex) : ℕ := (a .black i).val - (a .white i).val - 1
def space (a : Rows) := ∑ i, width a i

def change (a : Rows) (d : Color) (s : Square) : Rows :=
  fun e i ↦ if d = e ∧ s.file = i then s.rank else a e i

private theorem behind (h : Paired a p.board) (f : m.src.file = m.dst.file)
    (empty : p.board m.dst = none) (k : Color) :
    m.dst.rank ≠ a k m.src.file := by
  intro r
  rw [f] at r
  exact (by rw [empty]; simp : p.board m.dst ≠ some ⟨k,.pawn⟩) ((h.on _ _).mpr r)

private theorem cannot_pass (h : Paired a p.board) (f : m.src.file = m.dst.file)
    (path : PathClear p.board m.src m.dst) (k : Color) :
    ¬ StrictlyBetween m.src.rank m.dst.rank (a k m.src.file) := by
  intro bet
  let s : Square := ⟨m.src.file,a k m.src.file⟩
  have no : p.board s = none := path s (.inl ⟨f,rfl,bet⟩)
  rw [(h.on s k).mpr rfl] at no
  contradiction

theorem row_step (h : Paired a p.board) (src : p.board m.src = some ⟨c,.pawn⟩)
    (adv : IsPawnAdvance p.board c m.src m.dst ∨
      IsPawnDoubleAdvance p.board c m.src m.dst) :
    m.src.file = m.dst.file ∧
    (∀ i, change a c m.dst .white i < change a c m.dst .black i) ∧
    space (change a c m.dst) < space a ∧
    (match c with
    | .white => m.dst.rank ≠ 7
    | .black => m.dst.rank ≠ 0) := by
  obtain ⟨f,empty⟩ : m.src.file = m.dst.file ∧ p.board m.dst = none :=
    adv.elim (fun t ↦ ⟨t.1,t.2.1⟩) (fun t ↦ ⟨t.1,t.2.1⟩)
  have prev := (h.on _ _).mp src
  have old := h.gap m.src.file
  have stop := behind h f empty c.other
  have bounds :
      (c = .white ∧ m.src.rank < m.dst.rank ∧ m.dst.rank < a .black m.src.file) ∨
      (c = .black ∧ m.dst.rank < m.src.rank ∧ a .white m.src.file < m.dst.rank) := by
    cases c
    · left
      refine ⟨rfl,?_⟩
      change m.dst.rank ≠ a .black m.src.file at stop
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at prev stop old ⊢
      rcases adv with ⟨_,_,r⟩ | ⟨_,_,path,t,u⟩
      · change m.src.rank.val + 1 = m.dst.rank.val at r
        omega
      · have ban := cannot_pass h f path .black
        unfold StrictlyBetween at ban
        simp only [Fin.ext_iff] at t u
        omega
    · right
      refine ⟨rfl,?_⟩
      change m.dst.rank ≠ a .white m.src.file at stop
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at prev stop old ⊢
      rcases adv with ⟨_,_,r⟩ | ⟨_,_,path,t,u⟩
      · change m.dst.rank.val + 1 = m.src.rank.val at r
        omega
      · have ban := cannot_pass h f path .white
        unfold StrictlyBetween at ban
        simp only [Fin.ext_iff] at t u
        omega
  refine ⟨f,?_,?_,?_⟩
  · intro i
    by_cases e : m.src.file = i
    · subst i
      rcases bounds with ⟨rfl,_,v⟩ | ⟨rfl,_,v⟩ <;> simpa [change,←f]
    · simpa [change,←f,e] using h.gap i
  · have rest : ∑ i ∈ univ.erase m.src.file, width (change a c m.dst) i =
        ∑ i ∈ univ.erase m.src.file, width a i := by
      apply sum_congr rfl
      intro i mem
      simp [width,change,←f,(mem_erase.mp mem).1.symm]
    unfold space
    rw [←add_sum_erase _ _ (mem_univ m.src.file),←add_sum_erase _ (width a)
        (mem_univ m.src.file),rest]
    rcases bounds with ⟨rfl,v,w⟩ | ⟨rfl,v,w⟩ <;>
      simp only [Fin.lt_def,Fin.ext_iff] at v w prev old <;> simp [width,change,←f] <;> omega
  · have lim := (a .black m.src.file).isLt
    rcases bounds with ⟨rfl,v,w⟩ | ⟨rfl,v,w⟩ <;> simp only [Fin.lt_def,ne_eq,Fin.ext_iff] at w ⊢ <;> omega


theorem Paired.idle (h : Paired a p.board) (leg : IsLegalPly p m)
    (free : ¬ IsCapture p m) {v : Piece} (s : p.board m.src = some v) (npc : v.kind ≠ .pawn) :
    Paired a (applyPly p m).board := by
  obtain ⟨w,src,_,_,_,pr,mv⟩ := leg.1
  cases Option.some.inj (s.symm.trans src)
  have prom := Progress.no_promotion pr npc
  have dst : p.board m.dst = none := by
    by_contra z
    exact free (.inl z)
  have off : ¬IsEnPassant p v m := fun ep ↦ free (.inr ⟨v,s,ep⟩)
  refine ⟨fun y k ↦ ?_,h.gap⟩
  rw [←h.on]
  change applyBoard p m y = _ ↔ _
  have np : v ≠ ⟨k,.pawn⟩ := fun e ↦ npc (congrArg Piece.kind e)
  by_cases dy : y = m.dst
  · simp [applyBoard,s,dy,movedPiece,prom,dst,np]
  by_cases sy : y = m.src
  · subst y
    simp [applyBoard,s,dy,np]
  cases hc : castleSide? v m with
  | none => simp [applyBoard,s,hc,dy,sy,off]
  | some side =>
    have ro := (Progress.castle_info hc mv).2.2.2.1
    have empty := History.rook_target_empty hc mv
    simp only [applyBoard,s,hc,ite_eq_right dy,ite_eq_right sy]
    split_ifs with t u
    · rw [t,empty]
      simp
    · rw [u,ro]
      simp
    · rfl

private theorem rank_inj {s t : Square} (e : s.file = t.file) :
    s.rank = t.rank ↔ s = t := by
  cases s; cases t
  simp_all

theorem Paired.advance (h : Paired a p.board) (leg : IsLegalPly p m)
    (free : ¬ IsCapture p m) (s : p.board m.src = some ⟨c,.pawn⟩) :
    Paired (change a c m.dst) (applyPly p m).board ∧
      space (change a c m.dst) < space a := by
  obtain ⟨w,src,_,ne,_,pr,mv⟩ := leg.1
  cases Option.some.inj (s.symm.trans src)
  have off : ¬IsEnPassant p ⟨c,.pawn⟩ m := fun ep ↦ free (.inr ⟨_,s,ep⟩)
  have adv : IsPawnAdvance p.board c m.src m.dst ∨
      IsPawnDoubleAdvance p.board c m.src m.dst := by
    rcases mv with p1 | p2 | ⟨_,v,cap,_⟩ | ep
    · exact .inl p1
    · exact .inr p2
    · exact (free (.inl (by rw [cap]; simp))).elim
    · contradiction
  obtain ⟨f,gap,smaller,stay⟩ := row_step h s adv
  have prom : m.promotion = none := by cases c <;> simpa [ValidPromotion,stay] using pr
  have dst : p.board m.dst = none := by
    by_contra z
    exact free (.inl z)
  refine ⟨⟨fun y d ↦ ?_,gap⟩,smaller⟩
  change applyBoard p m y = _ ↔ _
  have no : castleSide? ⟨c,.pawn⟩ m = none := by simp [castleSide?]
  simp only [applyBoard,s,off,false_and,ite_false,no,movedPiece,prom,change]
  by_cases u : c = d ∧ m.dst.file = y.file
  · rw [ite_eq_left u,rank_inj u.2.symm]
    obtain ⟨rfl,col⟩ := u
    by_cases e : y = m.dst
    · simp [e]
    rw [ite_eq_right e]
    have fy := col.symm.trans f.symm
    have before := (h.on m.src c).mp s
    rw [iff_false_intro e]
    split
    · simp
    rename_i nx
    rw [h.on,fy,←before,rank_inj fy]
    simp [nx]
  · rw [ite_eq_right u,←h.on]
    by_cases e : y = m.dst
    · subst y
      have neq : c ≠ d := fun z ↦ u ⟨z,rfl⟩
      simp [dst,neq]
    rw [ite_eq_right e]
    by_cases z : y = m.src
    · subst y
      have neq : c ≠ d := fun z ↦ u ⟨z,f.symm⟩
      simp [s,neq]
    rw [ite_eq_right z]

end Chess.Small.Wing.Run
