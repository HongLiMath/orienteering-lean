import Orienteering.GrowthIntegral

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


/-- A tree can be built from a starting vertex by adding one new vertex
at an edge leaving the reached set. The last addition is stored first. -/
inductive Outward (x : V) : List V → Pairs V → Prop where
  | start : Outward x [x] []
  | add {vs es u v} : Outward x vs es → u ∈ vs → v ∉ vs →
      Outward x (v :: vs) ((u,v) :: es)

/-- Insert u,v,u at the first occurrence of u. Only internal vertices
are returned, as in the definition of a route. -/
def detour (x y u v : V) : List V → List V
  | [] => if x = u then [v,u] else [u,v]
  | z :: zs => if x = u then v :: u :: z :: zs else z :: detour z y u v zs

theorem detour_length (I : Instance V) (x y u v : V) (zs : List V)
    (m : u ∈ route x y zs) :
    length I x y (detour x y u v zs) = length I x y zs + 2 * I.d u v := by
  induction zs generalizing x with
  | nil =>
    simp [route] at m
    have := I.symm v u
    rw [detour]
    split
    · next e => subst x; simp only [length]; grind
    · have e : y = u := by grind
      subst y; simp only [length]; grind
  | cons z zs ih =>
    rw [detour]
    split
    · next e =>
        subst x
        have := I.symm v u
        simp only [length]; grind
    · have mz : u ∈ route z y zs := by simp [route] at m ⊢; grind
      rw [length,ih z mz,length]
      grind

theorem detour_visits (x y u v : V) (zs : List V) (w : V)
    (m : w = v ∨ w ∈ route x y zs) : w ∈ route x y (detour x y u v zs) := by
  induction zs generalizing x with
  | nil => rw [detour]; split <;> simp [route] at * <;> grind
  | cons z zs ih =>
    rw [detour]
    split
    · simp [route] at m ⊢; grind
    · by_cases e : w = x
      · subst w; exact .head _
      have visit := ih z (by simp [route] at m ⊢; grind)
      simp [route] at visit ⊢
      grind

theorem detour_size (x y u v : V) (zs : List V) :
    (detour x y u v zs).length = zs.length + 2 := by
  induction zs generalizing x with
  | nil => rw [detour]; split <;> rfl
  | cons z zs ih =>
    rw [detour]
    split
    · rfl
    · simp [ih,Nat.add_assoc]

/-- When the last addition brought in the requested endpoint, end the
previous walk at its parent. Otherwise visit the leaf on a round trip.
There is one recursive call in either case. -/
def traverse (x y : V) : Pairs V → List V
  | [] => []
  | (u,v) :: es =>
    if v = y then traverse x u es ++ [u] else detour x y u v (traverse x y es)

theorem traverse_size (x y : V) (es : Pairs V) : (traverse x y es).length ≤ 2 * es.length := by
  induction es generalizing y with
  | nil => simp [traverse]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [traverse]
    split
    · have := ih u
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    rw [detour_size,List.length_cons]
    specialize ih y
    omega

variable {vs : List V} {es : Pairs V}

theorem Outward.tour (I : Instance V) (h : Outward x vs es) (endIn : y ∈ vs) :
    vs ⊆ route x y (traverse x y es) ∧
    length I x y (traverse x y es) + I.d x y ≤ 2 * cost I es := by
  induction h generalizing y with
  | start =>
    have := List.eq_of_mem_singleton endIn
    subst y
    refine ⟨fun z hz => by simp at hz; subst z; exact .head _,?_⟩
    simp only [traverse,length,I.diag,cost,total]
    grind
  | @add vs es u v old found new ih =>
    rw [traverse]
    have c : cost I ((u,v)::es) = I.d u v + cost I es := rfl
    rw [c]
    split
    · next eq =>
      subst y
      obtain ⟨covers,le⟩ := ih found
      refine ⟨?_,?_⟩
      · intro z m
        rcases List.mem_cons.mp m with rfl | m
        · simp [route]
        have := covers m
        simp [route] at this ⊢
        grind
      · rw [join_length I x u v _ [],length]
        have := I.triangle x u v
        grind
    · have mem : y ∈ vs := by simp at endIn; grind
      obtain ⟨covers,le⟩ := ih mem
      refine ⟨fun z m => detour_visits _ _ _ _ _ _ ((List.mem_cons.mp m).imp_right (fun a => covers a)),?_⟩
      rw [detour_length I _ _ _ _ _ (covers found)]
      grind

end Orienteering.Growth
