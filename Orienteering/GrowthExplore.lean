import Orienteering.GrowthWalk

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


/-- Orient the next edge out of the reached set. -/
def fringe (es : Pairs V) (vs : List V) :=
  (es ++ es.map Prod.swap).filter fun e => decide (e.1 ∈ vs ∧ e.2 ∉ vs)

theorem fringe_iff {es : Pairs V} {vs : List V} {u v : V} :
    (u,v) ∈ fringe es vs ↔
      ((u,v) ∈ es ∨ (v,u) ∈ es) ∧ u ∈ vs ∧ v ∉ vs := by
  simp only [fringe,List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_map]
  have eq : (∃ e ∈ es, Prod.swap e = (u,v)) ↔ (v,u) ∈ es := by
    constructor
    · rintro ⟨⟨a,b⟩,m,e⟩; simp at e; grind
    intro m; exact ⟨(v,u),m,rfl⟩
  rw [eq]

def explore (es : Pairs V) (vs : List V) (plan : Pairs V) : Nat → Pairs V
  | 0 => plan
  | n+1 =>
    match fringe es vs with
    | [] => plan
    | (u,v) :: _ => explore es (v :: vs) ((u,v) :: plan) n

def insideCost (I : Instance V) (vs : List V) (e : V × V) : Rat :=
  if e.1 ∈ vs ∧ e.2 ∈ vs then I.d e.1 e.2 else 0

variable {vs xs : List V} {es plan : Pairs V} {u v : V}

theorem inside_le (I : Instance V) (vs : List V) (es : Pairs V) :
    total (insideCost I vs) es ≤ cost I es := by
  apply Prune.Path.compare_sum
  intro e _
  unfold insideCost
  split
  · exact Rat.le_refl
  exact I.nonneg _ _

theorem inside_grows (I : Instance V) (m : (u,v) ∈ fringe es vs) :
    I.d u v + total (insideCost I vs) es ≤ total (insideCost I (v :: vs)) es := by
  obtain ⟨edge,visited,new⟩ := fringe_iff.mp m
  let diff := fun e => insideCost I (v :: vs) e - insideCost I vs e
  have inc : ∀ e ∈ es, 0 ≤ diff e := by
    intro e _
    have := I.nonneg e.1 e.2
    simp only [diff,insideCost,List.mem_cons]
    split <;> split <;> grind
  have charge : I.d u v ≤ total diff es := by
    rcases edge with f | f
    · have eq : diff (u,v) = I.d u v := by simp [diff,insideCost,visited,new]; grind
      exact eq ▸ one_le es inc f
    · have eq : diff (v,u) = I.d u v := by simp [diff,insideCost,visited,new,I.symm v u]; grind
      exact eq ▸ one_le es inc f
  unfold diff at charge
  rw [sum_sub] at charge
  grind

theorem explore_cost (I : Instance V) (n : Nat)
    (paid : cost I plan ≤ total (insideCost I vs) es) :
    cost I (explore es vs plan n) ≤ cost I es := by
  induction n generalizing vs plan with
  | zero => exact Rat.le_trans paid (inside_le ..)
  | succ n ih =>
    rw [explore]
    split
    · exact Rat.le_trans paid (inside_le ..)
    · next u v rest eq =>
      have m : (u,v) ∈ fringe es vs := eq.symm ▸ List.Mem.head _
      have bound := inside_grows I m
      apply ih
      change I.d u v + cost I plan ≤ _
      grind

theorem explore_size (es : Pairs V) (vs : List V) (plan : Pairs V) (n : Nat) :
    (explore es vs plan n).length ≤ plan.length + n := by
  induction n generalizing vs plan with
  | zero => simp [explore]
  | succ n ih =>
    rw [explore]
    split
    · omega
    · next u v rest eq =>
      have := ih (v :: vs) ((u,v) :: plan)
      simp only [List.length_cons] at this
      omega

def available {fs : List (Frame V)} (es : Pairs V) (xs : List V) :=
  ∀ u ∈ xs, ∀ v ∈ xs, (graph fs).edge u v → (u,v) ∈ es ∨ (v,u) ∈ es

theorem no_exit (whole : Connected (graph fs) (members xs) full)
    (all : available (fs := fs) es xs)
    (root : x ∈ xs) (here : x ∈ vs) (stop : fringe es vs = []) : xs ⊆ vs := by
  intro y hy
  by_cases yes : y ∈ vs
  · exact yes
  obtain ⟨u,v,⟨ux,vx,uv,vv,edge⟩,_⟩ :=
    whole (members vs) x y root trivial hy trivial here yes
  have := (fringe_iff (es := es) (vs := vs)).mpr ⟨all _ ux _ vx edge,uv,vv⟩
  simp [stop] at this

theorem explore_spec (I : Instance V) (whole : Connected (graph fs) (members xs) full)
    (all : available (fs := fs) es xs) (root : x ∈ xs) (here : x ∈ vs)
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

def tour (I : Instance V) (x y : V) (es : Pairs V) :=
  tidy x y (traverse x y (explore es [x] [] I.vertices.length))

theorem tour_size (I : Instance V) (x y : V) (es : Pairs V) :
    (tour I x y es).length ≤ 2 * I.vertices.length := by
  have h := explore_size es [x] [] I.vertices.length
  simp only [List.length_nil,Nat.zero_add] at h
  exact Nat.le_trans (tidy_sublist _ _ _).length_le
    (Nat.le_trans (traverse_size ..) (Nat.mul_le_mul_left _ h))

theorem tour_spec (I : Instance V) (whole : Connected (graph fs) (members xs) full)
    (all : available (fs := fs) es xs) (root : x ∈ xs) (finish : y ∈ xs) :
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

end Orienteering.Growth
