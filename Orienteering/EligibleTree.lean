import Orienteering.GrowthDiscount

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


theorem reduced_pos (h : History I A lam fs s) (qs : List (V × V)) (e : V × V) :
    0 ≤ residual (metric I) (eligible fs qs) e := by
  obtain ⟨u,v⟩ := e
  have le := skip_nonneg (xs := increments fs) (free qs)
    (fun b => b.weight * crosses b (u,v)) (fun b _ => Rat.mul_nonneg b.pos
      (by unfold crosses; split <;> grind))
  rw [incremental_price h] at le
  have := h.feasible u v
  unfold residual metric eligible
  dsimp only
  grind

theorem reduced_zero (h : History I A lam fs s) (m : b ∈ eligible fs qs)
    (edge : (graph fs).edge x y) (mx : b.mask x) (my : b.mask y) :
    residual (metric I) (eligible fs qs) (x,y) = 0 := by
  obtain ⟨mb,k⟩ := List.mem_filter.mp m
  have same : total (fun c => c.weight * crosses c (x,y)) (increments fs) =
      total (fun c => c.weight * crosses c (x,y)) (eligible fs qs) := by
    apply skip_zero
    intro c mc no
    have eq : c.mask x = c.mask y := by
      rcases laminar h _ mc _ mb with l | r | a
      · exact False.elim (no (free_below l k))
      · exact (r _ mx).trans (r _ my).symm
      have := a.flip _ mx
      have := a.flip _ my
      grind
    simp [crosses,eq,Rat.mul_zero]
  unfold residual metric
  rw [← same,incremental_price h,h.tight edge]
  grind

theorem support (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam) (qs : List (V × V)) :
    let bs := eligible (run I A lam).periods qs
    Support (completeTree I A lam) bs (residual (metric I) bs) := by
  have h := (record I A pos).1
  exact ⟨complete_tree I fixed pos,fun _ m => h.subtree (source (List.mem_filter.mp m).1 _),
    fun _ m _ edge mx my => reduced_zero h m edge mx my⟩

def growthFlow (I : Instance V) (A : V → Bool) (lam : Rat) (qs : List (V × V)) (n p : Nat) :=
  flow I (completeTree I A lam) (metric I) (eligible (run I A lam).periods qs) qs n p

theorem growth_flow (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam) {p : Nat}
    (pp : 0 < p) (r : Routes n qs ds) :
    let bs := eligible (run I A lam).periods qs
    let ps := growthFlow I A lam qs n p
    (∀ v, total (divergence v) ps = total (divergence v) qs) ∧
      objective (metric I) bs 1 ps ≤ objective (metric I) bs 1 ds + total Block.weight bs / (p : Rat) ∧
      ps.length ≤ iterations qs n p * (qs.length * (n+1)) + bs.length * I.vertices.length := by
  have h := (record I A pos).1
  exact flow_spec I (support I fixed pos qs) (eligible_nested h qs) (free_all _ qs)
    (reduced_pos h _) pp r

end Orienteering.Discount
