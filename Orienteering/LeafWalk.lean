import Orienteering.LeafExchange
import Orienteering.RoutedPiece

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {es plan : Pairs V} {x y : V}

theorem no_exit (whole : Connected f.graph (members xs) full)
    (all : ∀ u ∈ xs, ∀ v ∈ xs, f.graph.edge u v → (u,v) ∈ es ∨ (v,u) ∈ es)
    (root : x ∈ xs) (here : x ∈ vs) (stop : fringe es vs = []) : xs ⊆ vs := by
  intro y hy
  by_cases yes : y ∈ vs
  · exact yes
  obtain ⟨u,v,⟨ux,vx,uv,vv,edge⟩,_⟩ :=
    whole (members vs) x y root trivial hy trivial here yes
  have := (fringe_iff (es := es) (vs := vs)).mpr ⟨all _ ux _ vx edge,uv,vv⟩
  simp [stop] at this

theorem explore_spec (I : Instance V) (whole : Connected f.graph (members xs) full)
    (all : ∀ u ∈ xs, ∀ v ∈ xs, f.graph.edge u v → (u,v) ∈ es ∨ (v,u) ∈ es) (root : x ∈ xs) (here : x ∈ vs)
    (tree : Outward x vs plan) {n : Nat}
    (fuel : number I.vertices (fun z => z ∉ vs) ≤ n) :
    ∃ ws, xs ⊆ ws ∧ Outward x ws (explore es vs plan n) := by
  induction n generalizing plan vs with
  | zero =>
    refine ⟨vs,?_,tree⟩
    intro z _
    by_cases m : z ∈ vs
    · exact m
    have pos := number_pos (A := fun z => z ∉ vs) (I.complete z) m
    omega
  | succ n ih =>
    rw [explore]
    split
    · next eq => exact ⟨vs,no_exit whole all root here eq,tree⟩
    · next u v rest eq =>
      have m : (u,v) ∈ fringe es vs := eq.symm ▸ List.Mem.head _
      obtain ⟨_,a,b⟩ := fringe_iff.mp m
      have lt := number_strict (A := fun z => z ∉ v :: vs) (B := fun z => z ∉ vs)
        I.vertices (fun _ h hz => h (.tail _ hz)) (I.complete v) b (fun h => h (.head _))
      exact ih (.tail _ here) (.add tree a b) (by omega)

theorem tour_spec (I : Instance V) (whole : Connected f.graph (members xs) full)
    (all : ∀ u ∈ xs, ∀ v ∈ xs, f.graph.edge u v → (u,v) ∈ es ∨ (v,u) ∈ es) (root : x ∈ xs) (finish : y ∈ xs) :
    xs ⊆ route x y (tour I x y es) ∧
    length I x y (tour I x y es) + I.d x y ≤ 2 * cost I es := by
  have fuel : number I.vertices (fun z => z ∉ [x]) ≤ I.vertices.length := List.length_filter_le _ _
  obtain ⟨ws,sub,tree⟩ := explore_spec I whole all root (.head _) .start fuel
  obtain ⟨covers,low⟩ := tree.tour I (sub finish)
  have le := explore_cost (es := es) (plan := []) (vs := [x]) I I.vertices.length (by
    apply total_nonneg
    intro e _
    unfold insideCost
    split
    · exact I.nonneg _ _
    exact Rat.le_refl)
  constructor
  · intro v mv
    have hit := covers (sub mv)
    simp [tour,route,mem_tidy] at hit ⊢
    grind
  · have cut := shortcut_length I x y
      (tidy_sublist x y (traverse x y (explore es [x] [] I.vertices.length)))
    unfold tour
    grind

def induced (f : Wood V) (xs : List V) :=
  f.links.filter (fun e => decide (e.1 ∈ xs ∧ e.2 ∈ xs))

def walk (I : Instance V) (f : Wood V) (x y : V) (xs : List V) :=
  tour I x y (induced f xs)

theorem walk_ok (I : Instance V) (whole : Connected f.graph (members xs) full)
    (start : x ∈ xs) (finish : y ∈ xs) :
    xs ⊆ route x y (walk I f x y xs) ∧
    length I x y (walk I f x y xs) + I.d x y ≤ 2 * cost I (induced f xs) := by
  refine tour_spec I whole ?_ start finish
  intro u hu v hv edge
  rcases edge with uv | vu
  · exact .inl (List.mem_filter.mpr ⟨uv,decide_eq_true ⟨hu,hv⟩⟩)
  exact .inr (List.mem_filter.mpr ⟨vu,decide_eq_true ⟨hv,hu⟩⟩)

def views (xs : List V) : List V → List (List V × V)
  | [] => []
  | v :: vs => (xs,v) :: views (xs.filter (fun w => decide (w ≠ v))) vs

theorem views_size (xs vs : List V) : (views xs vs).length = vs.length := by
  induction vs generalizing xs with
  | nil => rfl
  | cons v vs ih => simp [views,ih]

theorem views_eq (xs vs : List V) :
    (views xs vs).map (fun e => (members e.1,e.2)) = states (members xs) vs := by
  induction vs generalizing xs with
  | nil => rfl
  | cons v vs ih =>
    have eq : members (xs.filter (fun w => decide (w ≠ v))) = rest (members xs) (one v) := by
      funext w; simp [members,rest,one]
    simp only [views,states,List.map_cons,ih,eq]

end Wood

end Orienteering.Growth.Param
