import Orienteering.LeafCount

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

/-- Output the vertices removed by sweep, in a specified order within
each block. The rules consulted at both levels are the same. -/
def removals (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V) :
    Nat → List V
  | 0 => []
  | n+1 =>
    match ps.filter (eligible f.links xs) with
    | [] => []
    | p :: _ => peelRun I f bs ps xs p I.vertices.length ++ removals I f bs ps (dropSet xs p) n

inductive Refined (T : Hierarchy V) (E : Prune.Graph V) :
    Region V → Region V → List V → Prop
  | stop (U) : Refined T E U U []
  | cut {U S Z xs ys} : T.rule S → Leaf E U S →
      (Live T E U → Order (Good T E U S) U (rest U S) xs) →
      Refined T E (rest U S) Z ys → Refined T E U Z (xs ++ ys)

theorem refined (I : Instance V) (f : Wood V) (h : Lists T bs ps)
    (xs : List V) (n : Nat) :
    Refined T f.graph (members xs) (members (sweep f.links ps xs n)) (removals I f bs ps xs n) := by
  induction n generalizing xs with
  | zero => exact .stop _
  | succ n ih =>
    simp only [sweep,removals]
    cases eq : ps.filter (eligible f.links xs) with
    | nil => exact .stop _
    | cons p bs' =>
      have m : p ∈ ps.filter (eligible f.links xs) := eq.symm ▸ List.Mem.head _
      obtain ⟨rule,chosen⟩ := List.mem_filter.mp m
      have leaf := eligible_iff.mp chosen
      have ok := (h.2 _).mpr ⟨p,rule,rfl⟩
      have more := ih (dropSet xs p)
      rw [dropSet_eq] at more
      exact .cut ok leaf (fun live => peelRun_ok (I := I) h (live.ready ok leaf)
        (List.length_filter_le _ _)) more

section
omit [DecidableEq V]

variable {z : V}

theorem Refined.blocks (a : Refined T E U Z vs) : Blocks T E U Z := by
  induction a with
  | stop => exact .stop _
  | cut r l _ _ ih => exact .cut r l ih

theorem in_block (h : Live T E U) (root : U z) (safe : Safe T z)
    (a : T.rule S) (la : Leaf E U S) (o : Order (Good T E U S) U (rest U S) vs) :
    Order (fun F v => AtLeaf T E U F S v) U (rest U S) vs := by
  have k := h.part root safe a la
  apply o.promote (fun _ t => t) h.whole
  intro F v up keep conn step
  exact ⟨step,a,fun _ d e => (k.during up keep conn step).mark d (fun _ _ => trivial) e⟩

theorem Refined.order (a : Refined T E U Z vs) (live : Live T E U) (root : U z) (safe : Safe T z) :
    Order (Next T E U) U Z vs := by
  induction a with
  | stop => exact .stop _
  | @cut U A J xs ys a la part tail ih =>
    have first : Order (Next T E U) U (rest U A) xs :=
      (in_block live root safe a la (part live)).weaken (fun _ t => t)
        (fun _ _ p => ⟨_,p⟩)
    have more := ih (live.remove root safe a la) ⟨root,safe a⟩
    exact first.thenDo (more.weaken (fun _ t => t) (fun up _ e => e.lift_start a up))

end

end Wood

end Orienteering.Growth.Param
