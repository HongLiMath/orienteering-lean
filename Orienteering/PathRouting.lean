import Orienteering.PathDiscount

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


variable {ts : List (Trip V)} {p : Nat}

theorem Paired.net (h : Paired qs ts) (v : V) :
    total (divergence v) (arcs ts) = total (divergence v) qs := by
  have eq : Units (ts.map Trip.src) (ts.map Trip.dst) (arcs ts) := by
    have paths := h.paths
    clear h
    induction ts with
    | nil => intro w; simp only [arcs,List.flatMap_nil,List.map_nil,total,count]; grind
    | cons t ts ih =>
      obtain ⟨p,tail⟩ := List.forall_mem_cons.mp paths
      intro w
      have k := ih tail w
      rw [arcs,List.flatMap_cons,total_append,p.1.net]
      simp only [arcs,count,divergence,List.map_cons,total] at k ⊢; grind
  have q := request_units (es := qs) (qs := qs) (fun _ => rfl) v
  rw [eq,h.froms,q]
  exact congrArg (count v (qs.map Prod.fst) - ·) (perm_total h.tos _)

def paths (I : Instance V) (A : V → Bool) (lam : Rat) (qs : List (V × V)) (n p : Nat) :=
  pairPaths (growthFlow I A lam qs n p) qs

theorem paths_spec (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ R) (pp : 0 < p) (r : Routes n qs ds) :
    let N := I.vertices.length
    let bs := eligible (run I A lam).periods qs
    let ts := paths I A lam qs n p
    Paired qs ts ∧
      total (metric I) (arcs ts) - rebate bs ts ≤
        objective (metric I) bs 1 ds + (N : Rat)*R/(p : Rat) ∧
      (arcs ts).length ≤ iterations qs n p * (qs.length * (n+1)) + 3*N*N*N := by
  obtain ⟨net,le,len⟩ := growth_estimate I fixed pos bound pp r
  obtain ⟨ok,used,left,sub,part⟩ := pair_spec net
  have cost := path_objective sub part (reduced_pos (record I A pos).1 qs)
  rw [ok.price (free_all _ qs)] at cost
  have size := part.length_eq
  rw [List.length_append] at size
  refine ⟨ok,Rat.le_trans cost le,Nat.le_trans sub.length_le ?_⟩
  omega

end Orienteering.Discount
