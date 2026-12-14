import Orienteering.BandPrice

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

open Growth.Completion Prune Param
variable [DecidableEq V] {b : Growth.Completion.Plan V} {J : Instance V}
    {A : V → Bool} {W lam r : Rat} {L F : Gap.Slot V → Rat} {anchors : List V}
    {rows : V → List (Atom V)} {fs : List (Frame V)} {s : Growth.State V}

omit [DecidableEq V] in
theorem cross_trace {P : Prune.Region V → V → Prop} {U Z : Prune.Region V}
    {ls : List (Prune.Region V × V)} (h : Prune.Trace P U Z ls)
    (lo : rewardSet J Z < r) (hi : r ≤ rewardSet J U) :
    ∃ z ∈ ls, r ≤ rewardSet J z.1 ∧ rewardSet J (rest z.1 (one z.2)) < r := by
  induction h with
  | stop => grind
  | @del U Z v xs live step rem ih =>
    by_cases l : rewardSet J (rest U (one v)) < r
    · exact ⟨(U,v),.head _,hi,l⟩
    obtain ⟨z,m,high,low⟩ := ih lo (by grind)
    exact ⟨z,.tail _ m,high,low⟩

def stages (J : Instance V) (b : Growth.Completion.Plan V) (fs : List (Frame V))
    (s : Growth.State V) (rule : V → Bool) :=
  Wood.views (larger J b.H fs rule) (sequence J b.H fs s rule)

theorem stage_count (hist : History J A lam fs s) (fixed : A b.x)
    (span : ∀ u, s.rep u = s.rep b.x) (rule : V → Bool) :
    (stages J b fs s rule).length ≤ J.vertices.length := by
  have := menu_size hist fixed span rule
  simpa only [Growth.Completion.Plan.menu,Growth.Completion.Plan.entries,List.length_map,stages] using this

private theorem interpolate {d s c x y f a b : Rat}
    (h : d ≤ s + 4*c*(x - a) + f + 4*(b*0))
    (lt : x < y) (nn : 0 ≤ c) : d ≤ s + 4*c*(y - a) + f := by
  have le := Rat.mul_le_mul_of_nonneg_left
    (show x-a ≤ y-a by grind) (show 0 ≤ 4*c from Rat.mul_nonneg (by decide) nn)
  rw [Rat.mul_zero,Rat.mul_zero,Rat.add_zero] at h
  grind

/-- Every intermediate real-valued quota is covered by a single
stage, even when the two adjacent rewards differ by an arbitrary amount. -/
theorem stage_at (pos : 0 ≤ lam) (hist : History J A lam fs s) (fixed : A b.x)
    (span : ∀ u, s.rep u = s.rep b.x)
    (l : Ledger J A lam fs s rows) (paths : Anchored J A b.H anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y xs) (rule : V → Bool)
    (lo : value J (Growth.Completion.keep J b.H fs) < r)
    (hi : r ≤ value J (larger J b.H fs rule)) :
    ∃ z ∈ stages J b fs s rule, r ≤ value J z.1 ∧
      (∀ ⦃v⦄, A v = true → v ∈ z.1) ∧
      Gap.Spans (finish J b.H fs).graph z.1 (b.H ++ real J b.H fs z.1) ∧
      2*Growth.cost J (real J b.H fs z.1) + 4*prices fs (unit b.H anchors) ≤
      2*length J b.x b.y xs + 4*lam*(r - reward J b.x b.y xs) +
        surcharge J rows fs b.x b.y xs := by
  obtain ⟨cut,ord⟩ := rule_step hist b.H fixed span rule
  rw [Strip.same_value] at lo hi
  obtain ⟨⟨U,v⟩,mem,high,low⟩ := cross_trace ord.trace lo hi
  have found := mem
  rw [← Wood.views_eq] at found
  obtain ⟨⟨ys,w⟩,m,eq⟩ := List.mem_map.mp found
  cases eq
  obtain ⟨mid,S,pt⟩ := Growth.Completion.during hist b.H span cut ord mem
  refine ⟨(ys,w),m,?_,mid.pins,⟨mid.pres _ (tree hist b.H span).spanning,
    fun _ a _ c e => Window.all_edges a c e⟩,?_⟩
  · rw [Strip.same_value]; exact high
  have alloc := guarded_allocation _ b.H (l.allocation hist (X := vertices b.x b.y xs) incl)
  have bill := marked_comparison hist l mid fixed span paths b.y xs alloc cut pt
  change rewardSet J (rest (members ys) (one w)) < r at low
  exact interpolate bill low pos

end Orienteering.Discount.Carve.Band.Boundary
