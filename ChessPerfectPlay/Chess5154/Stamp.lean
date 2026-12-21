module

public import ChessPerfectPlay.Chess5154.Pack

@[expose] public section

/-!
# Exact identifiers for the repetition rule

The raw en passant field is retained precisely when some legal move
uses it. Counters are ignored. The resulting index identifies exactly
the equivalence classes in the source definition of SamePosition.
-/

namespace Chess.History

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (p : Position) (pc : Piece) (m : Ply) : Decidable (IsEnPassant p pc m) := by
  unfold IsEnPassant
  infer_instance

def enabled (p : Position) : Bool :=
  p.enPassantTarget.isSome && (Exec.moves p).any fun m ↦
    (p.board m.src).any fun pc ↦ decide (IsEnPassant p pc m)

theorem enabled_iff (p : Position) : enabled p = true ↔
    ∃ m, IsLegalPly p m ∧ ∃ pc, p.board m.src = some pc ∧ IsEnPassant p pc m := by
  simp only [enabled, Bool.and_eq_true, List.any_eq_true, Exec.mem_moves,
    Option.any_eq_true, decide_eq_true_eq]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨m, _, _, _, he⟩ := h
  rw [he.2.2.1]; rfl

def canonical (p : Position) : Position :=
  { p with
    halfmoveClock := 0
    enPassantTarget := if enabled p then p.enPassantTarget else none }

theorem same_canonical (p : Position) : SamePosition p (canonical p) := by
  by_cases h : enabled p
  · refine SamePosition.of_fields rfl rfl rfl ?_
    simp [canonical, h]
  refine ⟨fun _ ↦ rfl, rfl, rfl, fun m ↦ ⟨?_, ?_⟩⟩
  · exact fun hm ↦ (h ((enabled_iff p).mpr ⟨m, hm⟩)).elim
  rintro ⟨_, pc, _, he⟩
  have := he.2.2.1
  simp [canonical,h] at this

theorem unique {p q : Position} (e : SamePosition p q) : canonical p = canonical q := by
  have hf : (enabled p = true) ↔ (enabled q = true) := by
    rw [enabled_iff,enabled_iff]
    exact exists_congr e.2.2.2
  unfold canonical
  simp only [hf,e.board,e.2.1,e.2.2.1]
  by_cases h : enabled q
  · obtain ⟨m,hm⟩ := (enabled_iff q).mp h
    obtain ⟨_,_,_,hp⟩ := (e.2.2.2 m).mpr hm
    obtain ⟨_,_,_,hq⟩ := hm
    rw [hp.2.2.1,hq.2.2.1]
  simp [h]

def stamp (p : Position) : ℕ := Pack.position (canonical p)

theorem bounded (p : Position) : stamp p < 2^256 :=
  Pack.bound (p := canonical p) (Nat.zero_le _)

@[simp] theorem stamp_eq {p q : Position} : stamp p = stamp q ↔ SamePosition p q := by
  refine ⟨fun e ↦ ?_,fun h ↦ congrArg Pack.position (unique h)⟩
  have he := same_canonical p
  rw [show canonical p = canonical q from Pack.injective e] at he
  exact he.trans (same_canonical q).symm

/-- Freeze only the keys seen at least twice strictly before the start of a continuation. -/
def stale (xs : List Position) : Finset ℕ :=
  let ks := xs.map stamp
  ks.toFinset.filter (fun z ↦ 2 ≤ ks.count z)

theorem mem_stale {xs : List Position} {z : ℕ} :
    z ∈ stale xs ↔ 2 ≤ (xs.map stamp).count z := by
  simp only [stale,Finset.mem_filter,List.mem_toFinset]
  exact ⟨And.right, fun h ↦ ⟨List.count_pos_iff.mp (by omega),h⟩⟩

theorem repeated {g : Game} {n : ℕ} :
    g.RepeatedAtLeast n ↔ n ≤ (g.positions.map stamp).count (stamp g.current) := by
  let v : List.Vector ℕ g.positions.length := ⟨g.positions.map stamp, by simp⟩
  have spec (i : Fin g.positions.length) :
      v.get i = stamp g.current ↔ SamePosition (g.positions.get i) g.current := by
    change (g.positions.map stamp)[i.val]'(by simp) = _ ↔ _
    rw [List.getElem_map,stamp_eq]; rfl
  let T := { i : Fin g.positions.length // v.get i = stamp g.current }
  have card : Fintype.card T = (g.positions.map stamp).count (stamp g.current) := by
    unfold T
    rw [Fintype.card_subtype, Fin.card_filter_univ_eq_vector_get_eq_count]
    rfl
  conv_rhs => rw [← card, ← Fintype.card_fin n]
  constructor
  · rintro ⟨f, inj, ok⟩
    exact Fintype.card_le_of_injective (fun i ↦ (⟨f i, (spec _).mpr (ok i)⟩ : T))
      (fun _ _ h ↦ inj (congrArg Subtype.val h))
  intro h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨fun i ↦ (f i).val, fun _ _ h ↦ f.injective (Subtype.ext h),
    fun i ↦ (spec _).mp (f i).property⟩

theorem three {g : Game} : g.RepeatedAtLeast 3 ↔ stamp g.current ∈ stale g.previous := by
  rw [repeated,mem_stale]
  simp only [Game.positions,List.map_cons,List.count_cons_self]
  omega

theorem five_three {g : Game} (h : g.RepeatedAtLeast 5) : g.RepeatedAtLeast 3 :=
  repeated.mpr (le_trans (by decide : 3 ≤ 5) (repeated.mp h))

end Chess.History
