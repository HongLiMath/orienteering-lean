import Orienteering.TreeRoute

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Prune Growth.Param Growth.Param.Wood
variable {f : Wood V} {D : Region V} {b : Block V} {all top : List (Block V)}


omit [DecidableEq V] in
theorem next_inside (conn : Connected f.graph full D) (dx : D x) (dy : D y)
    {J : Region V} (cut : Exit f.graph full J x z) (no : ¬ J y) : D z := by
  obtain ⟨a,b,k,_,db⟩ := conn _ x y trivial dx trivial dy cut.1.2.2.1 no
  exact (cut.2 _ _ k).2 ▸ db

theorem Spine.stays (h : Spine I f y x es) (tree : Tree f)
    (conn : Connected f.graph full D) (dx : D x) (dy : D y) :
    ∀ e ∈ es, f.graph.edge e.1 e.2 ∧ D e.1 ∧ D e.2 := by
  induction h with
  | nil => simp
  | cons edge no path ih =>
    have dz := next_inside conn dx dy (tree.cut _ edge) no
    rw [List.forall_mem_cons]
    exact ⟨⟨edge,dx,dz⟩,ih dz⟩

theorem Spine.trail (h : Spine I f y x es) : Trail x y es := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ ih => exact .cons ih

theorem Spine.length (h : Spine I f y x es) (tree : Tree f)
    (conn : Connected f.graph full D) (dx : D x) (dy : D y) :
    es.length ≤ number I.vertices D := by
  induction h generalizing D with
  | nil => exact Nat.zero_le _
  | @cons x z es e no path ih =>
    have cut := tree.cut I e
    have dz := next_inside conn dx dy cut no
    have lt : number I.vertices (both (rest full (side I f x z)) D) < number I.vertices D :=
      number_strict _ (fun _ t => t.2) (I.complete x) dx (fun t => t.1.2 rfl)
    have le := ih ((conn.remove cut).restrict (fun _ _ => trivial))
      ⟨⟨trivial,cut.1.2.2.2.1⟩,dz⟩ ⟨⟨trivial,no⟩,dy⟩
    rw [List.length_cons]; omega

theorem Spine.no_return (h : Spine I f y z es) (tree : Tree f)
    (conn : Connected f.graph full (accepts b.mask))
    (edge : f.graph.edge x z) (no : ¬ side I f x z y)
    (mx : b.mask x) (mz : ¬ b.mask z) : ¬ b.mask y ∧ load b es = 0 := by
  have cut := tree.cut I edge
  have off (u : V) (hu : ¬ side I f x z u) : ¬b.mask u :=
    fun mu => mz (next_inside (D := accepts b.mask) (x := x) (z := z) (y := u) conn mx mu cut hu)
  have away := h.stays tree (cut.flip.connected tree.spanning) cut.1.2.2.2.1 no
  refine ⟨off _ no,?_⟩
  rw [← Prune.sum_zero es]
  apply congr_total
  intro e m
  obtain ⟨_,l,u⟩ := away e m
  have := off _ l
  have := off _ u
  unfold crosses; grind

/-- Count the two outside arcs too, one if the entry lies in the
subblock and one if the exit does. -/
theorem Spine.crossings (h : Spine I f y x es) (tree : Tree f)
    (conn : Connected f.graph full (accepts b.mask)) :
    load b es + bit (b.mask x) + bit (b.mask y) ≤ 2 := by
  induction h with
  | nil => simp only [load,total,bit]; split <;> grind
  | @cons x z es edge no path ih =>
    change crosses b (x,z) + load b es + bit (b.mask x) + bit (b.mask y) ≤ 2
    by_cases out : b.mask x ∧ ¬b.mask z
    · obtain ⟨my,eq⟩ := path.no_return tree conn edge no out.1 out.2
      simp [crosses,bit,eq,out.1,Bool.eq_false_iff.mpr out.2,Bool.eq_false_iff.mpr my]
      <;> grind
    cases hx : b.mask x <;> cases hz : b.mask z <;>
      simp [crosses,bit,hx,hz] at ih out ⊢ <;> grind

end Orienteering.Discount
