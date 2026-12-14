import Orienteering.CarveBudget

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


variable {M p : Nat} {a₀ : V} {js : List (Group V)} {links : List (V × V)}
  {walks : Group V → List (V × V)} {lam B : Rat}

def routed (I : Instance V) (A : V → Bool) (lam B : Rat) (n p : Nat)
    (js : List (Group V)) (links : List (V × V)) := flowEdges I A lam B n p js ++ links

/-- Apply the actual discounted flow solver. The lower bound refers to
the generated arcs, including the very same links used in the cost bound. -/
theorem Service.solve (s : Service I g α κ n M x y qs es Z A js links walks)
    (d : Demand I A Z a₀ x y js links qs)
    (fixed : A x) (pos : 0 ≤ lam) (bound : ∀ v, I.d x v ≤ B) (pp : 0 < p) :
    let fs := (Growth.run I A lam).periods
    let sol := Batch.solveGroup I A lam B n p
    let H := routed I A lam B n p js links
    Batch.good js sol ∧
    2*(I.d a₀ y - I.d a₀ x) + Transport.span I qs ≤ 2*total (metric I) H ∧
    total (metric I) H - 2*total Block.weight (Batch.claimed I fs js sol) ≤
      objective (metric I) (increments fs) 1 es + Batch.missed I fs js walks +
        Batch.error fs p + total (metric I) links := by
  obtain ⟨good,upper⟩ := Batch.solve_spec I fixed pos bound pp s.apart s.applies
  obtain ⟨_,sizes,sep⟩ := d.spread
  refine ⟨good,good.long I d.req sizes sep d.dev,?_⟩
  have h := (record I A pos).1
  have le := Batch.interior_le h s.inside
  dsimp only [routed,flowEdges]
  rw [total_append]
  grind

omit [DecidableEq V] in
theorem singleton_span (I : Instance V) (x y : V) :
    Transport.span I [(x,y)] = I.d x y := by
  simp only [Transport.span,total,Rat.add_zero]

theorem Service.reversal (s : Service I g α κ n M x y [(x,y)] es Z A js links walks)
    (bad : Grid.bad I a₀ (x,y))
    (fixed : A x) (pos : 0 ≤ lam) (bound : ∀ v, I.d x v ≤ B) (pp : 0 < p) :
    let H := routed I A lam B n p js links
    2*(I.d a₀ y - I.d a₀ x) + I.d x y ≤ 2*total (metric I) H := by
  have demand := s.demand (a₀ := a₀) (by
    refine ⟨I.d x y,?_,by simp [Transport.Separated]⟩
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact Rat.le_refl) (by
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact bad)
  have res := (s.solve demand fixed pos bound pp).2.1
  rw [singleton_span] at res
  exact res

end Orienteering.Discount.Carve
