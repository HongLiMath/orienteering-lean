import Orienteering.PrefixBound

/-! A lower bound for the actual intermediate table. For the diameter
guess, the start to finish strip contains the whole vertex set. Agreement
with each simple prefix then records every vertex of this prefix. -/
namespace Orienteering.Prefix
open Grid Strip
variable {V : Type}

theorem upper_member (xs : List Rat) (ne : xs ≠ []) :
    ∃ R ∈ xs, ∀ d ∈ xs, d ≤ R := by
  induction xs with
  | nil => contradiction
  | cons s xs ih =>
    by_cases e : xs = []
    · subst xs; simp [Rat.le_refl]
    obtain ⟨r,m,le⟩ := ih e
    by_cases h : s ≤ r
    · exact ⟨r,.tail _ m,List.forall_mem_cons.mpr ⟨h,le⟩⟩
    exact ⟨s,.head _,List.forall_mem_cons.mpr
      ⟨Rat.le_refl,fun d dm => Rat.le_trans (le d dm) (by grind)⟩⟩

theorem diameter (I : Instance V) (a : V) :
    ∃ R ∈ radii I, ∀ u v, I.d u v ≤ R := by
  have m (u v : V) : I.d u v ∈ radii I :=
    List.mem_flatMap.mpr ⟨_,I.complete u,List.mem_map.mpr ⟨_,I.complete v,rfl⟩⟩
  obtain ⟨R,h,b⟩ := upper_member _ (List.ne_nil_of_mem (m a a))
  exact ⟨R,h,fun u v => b _ (m u v)⟩

variable [DecidableEq V]

theorem partition (x : V) (ps : List (Row V)) :
    (ps.filter (fun q => decide (x ∉ q.visits))).length +
    (ps.filter (fun q => decide (x ∈ q.visits))).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : x ∈ q.visits <;> simp [h] at ih ⊢ <;> omega

/-- If rows distinguish every subset of the listed vertices, the table
contains at least one row per subset. No ordering on vertices is used. -/
theorem distinguish {xs : List V} {ps : List (Row V)} (nd : xs.Nodup)
    (all : ∀ ys : List V, ys.Sublist xs → ∃ q ∈ ps, ∀ v ∈ xs, v ∈ q.visits ↔ v ∈ ys) :
    2^xs.length ≤ ps.length := by
  induction xs generalizing ps with
  | nil =>
    obtain ⟨q,m,_⟩ := all [] .slnil
    exact List.length_pos_of_mem m
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two,← partition x ps]
    apply Nat.add_le_add
    · apply ih nd'
      intro ys sub
      obtain ⟨q,m,eq⟩ := all ys (sub.cons x)
      have absent : x ∉ q.visits := fun h => fresh (sub.subset ((eq x (.head _)).mp h))
      exact ⟨q,List.mem_filter.mpr ⟨m,decide_eq_true absent⟩,fun v vm => eq v (.tail _ vm)⟩
    · apply ih nd'
      intro ys sub
      obtain ⟨q,m,eq⟩ := all (x::ys) (sub.cons₂ x)
      have seen : x ∈ q.visits := (eq x (.head _)).mpr (.head _)
      refine ⟨q,List.mem_filter.mpr ⟨m,decide_eq_true seen⟩,?_⟩
      intro z zm
      have ne : z ≠ x := by intro h; subst z; contradiction
      simp [eq z (.tail _ zm),ne]

theorem entire_strip (I : Instance V) (a : V) :
    available I a .start .finish = I.vertices := by
  apply List.filter_eq_self.mpr
  intro v h
  simp [region,past,h]

omit [DecidableEq V] in
theorem small_clique (I : Instance V) (a : V) {R : Rat} (nn : 0 ≤ R) (vs : List V)
    (bound : ∀ u ∈ vs, ∀ z ∈ vs, I.d u z ≤ R) : Limited I a R vs ∧ Small I a R vs := by
  induction vs with
  | nil => exact ⟨fun _ m => (List.not_mem_nil m).elim,trivial⟩
  | cons u vs ih =>
    obtain ⟨b,s⟩ := ih (fun v m w h => bound v (.tail _ m) w (.tail _ h))
    constructor
    · intro z m h
      rcases List.mem_append.mp m with first|later
      · obtain ⟨v,vm,rfl⟩ := List.mem_map.mp first
        exact bound u (.head _) v (.tail _ vm)
      exact b z later h
    · cases vs with
      | nil => trivial
      | cons v vs =>
        have := bound u (.head _) v (.tail _ (.head _))
        have := I.triangle a u v
        exact ⟨by grind,s⟩

theorem large_on_clique (I : Instance V) (a : V) {R : Rat} (A : List V) (ndA : A.Nodup)
    (fresh : a ∉ A) (b : ∀ u ∈ a::A, ∀ z ∈ a::A, I.d u z ≤ R) :
    2 ^ A.length ≤ (table I a R (available I a .start .finish) a I.vertices.length).length := by
  rw [entire_strip]
  apply distinguish ndA
  intro ys sub
  have nd : (a::ys).Nodup := List.nodup_cons.mpr
    ⟨fun m => fresh (sub.subset m),sub.nodup ndA⟩
  obtain ⟨zs,y,h⟩ := snoc (show a::ys ≠ [] by simp)
  have e : Ends a y (a::ys) := ⟨⟨ys,rfl⟩,⟨zs,h⟩⟩
  have count := nodup_bound _ _ nd (fun _ _ => I.complete _)
  have nn := Rat.le_trans (I.nonneg a a) (b a (.head _) a (.head _))
  have sub' := (sub.cons₂ a).subset
  obtain ⟨lim,small⟩ := small_clique I a nn (a::ys) (fun u m z p => b u (sub' m) z (sub' p))
  obtain ⟨p,m,t⟩ := represents nn I.vertices.length (Nat.le_succ _) (Nat.le_succ_of_le count)
    e nd (fun _ _ => I.complete _) lim small
  refine ⟨p,m,?_⟩
  intro v vm
  have ne : v ≠ a := by intro h; subst v; contradiction
  have top := b a (.head _) p.top (sub' t.high.1)
  have low := I.nonneg a v
  rw [t.same v (by grind),List.mem_cons,or_iff_right ne]

theorem large_at_diameter (I : Instance V) (a : V) {R : Rat} (b : ∀ u v, I.d u v ≤ R) :
    2 ^ (I.vertices.length - 1) ≤
      (table I a R (available I a .start .finish) a I.vertices.length).length := by
  rw [← List.length_erase_of_mem (I.complete a)]
  exact large_on_clique I a _ (I.once.erase a) I.once.not_mem_erase (fun u _ v _ => b u v)

theorem large_table (I : Instance V) (a : V) :
    ∃ R ∈ radii I, 2 ^ (I.vertices.length - 1) ≤
      (table I a R (available I a .start .finish) a I.vertices.length).length := by
  obtain ⟨_,m,h⟩ := diameter I a
  exact ⟨_,m,large_at_diameter I a h⟩

end Orienteering.Prefix
