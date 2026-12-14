import Orienteering.GrowthExplore
import Orienteering.GrowthBound

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


theorem available_surviving (fs : List (Frame V)) (xs : List V) :
    available (fs := fs) (surviving fs xs) xs := by
  intro u hu v hv edge
  rcases edge with uv | vu
  · exact .inl (List.mem_filter.mpr ⟨uv,decide_eq_true ⟨hu,hv⟩⟩)
  exact .inr (List.mem_filter.mpr ⟨vu,decide_eq_true ⟨hv,hu⟩⟩)

/-- Run once, prune once, and use the resulting edges for the tour.
Neither a quota nor a comparison walk is an input. -/
def ordinary (I : Instance V) (A : V → Bool) (lam : Rat) (x y : V) : List V :=
  tour I x y (treeEdges I A lam)

theorem walk_spec (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    (finish : A y = true) :
    treeSet I A lam ⊆ route x y (ordinary I A lam x y) ∧
    length I x y (ordinary I A lam x y) + I.d x y ≤ 2 * cost I (treeEdges I A lam) := by
  have h := (record I A pos).1
  have whole := h.pruned.1.connected (spanning I pos start).2.1
  exact tour_spec I whole (available_surviving _ _)
    (permanent_mem I pos start) (permanent_mem I pos finish)

theorem route_bound (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    (finish : A y = true) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs) :
    let p := ordinary I A lam x y
    let credit := value I (treeSet I A lam)
    credit ≤ reward I x y p ∧
    length I x y p + I.d x y ≤ 2 * length I x y zs + 4 * lam * (credit - reward I x y zs) := by
  obtain ⟨sub,bound⟩ := walk_spec I pos start finish
  have tree := tree_bound I pos x y zs start incl
  exact ⟨value_mono I (fun _ m => sub m),by grind⟩

/-- The unadjusted case of Section 2.2, for arbitrary vertex rewards. -/
theorem matched (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    (finish : A y = true) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (eq : value I (treeSet I A lam) = reward I x y zs) :
    reward I x y zs ≤ reward I x y (ordinary I A lam x y) ∧
    excess I x y (ordinary I A lam x y) ≤ 2 * excess I x y zs := by
  obtain ⟨credit,price⟩ := route_bound I pos start finish zs incl
  rw [eq] at credit price
  exact ⟨credit,by unfold excess; grind⟩

theorem ordinary_size (I : Instance V) (A : V → Bool) (lam : Rat) (x y : V) :
    (ordinary I A lam x y).length ≤ 2 * I.vertices.length := tour_size ..

def arc (I : Instance V) (A : V → Bool) (lam : Rat) (a x y : V) (i j : Nat) : Arc V :=
  let fs := (run I A lam).periods
  let xs := kept I fs
  let p := tour I x y (surviving fs xs)
  ⟨i,j,x :: p,value I xs,length I x y p + I.d a x - I.d a y,0⟩

theorem arc_collects (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    (finish : A y = true) (a : V) (i j : Nat) :
    let e := arc I A lam a x y i j
    e.credit ≤ value I (e.emit ++ [y]) := by
  exact value_mono I (fun _ m => (walk_spec I pos start finish).1 m)

end Orienteering.Growth
