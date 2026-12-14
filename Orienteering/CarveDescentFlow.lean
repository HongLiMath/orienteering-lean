import Orienteering.CarveRetreatSum
import Orienteering.CarveFarDrop

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

open Growth.Completion.Restricted.Series.Landmarks Prune.Path DP Growth
variable {q d n k : Nat} {rs : List (V × V)} {A : V → Bool} {lam U : Rat}

theorem request_size (x y : V) (rs : List (V × V)) :
    (requests x y rs).length = 2*rs.length+1 := by
  induction rs generalizing y with
  | nil => rfl
  | cons z rs ih =>
    obtain ⟨u,v⟩ := z
    rw [requests,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

/-- The same requests work at every multiplier. The comparison fixes
the requests; the flow is computed without its edges. -/
theorem Distant.requests_large (far : Distant I a q d R (route x y xs)) (pos : 0 < R)
    (lim : Strip.Limited I a R (route x y xs)) :
    ∃ rs, Pieces x y rs (steps x y xs) ∧
      (requests x y rs).length ≤ 2*(steps x y xs).length+1 ∧
      ((q:Rat)-3)*R < 6*Transport.reverseGain I a rs := by
  obtain ⟨u,v,ys,seg,save⟩ := far.large pos lim
  have mono := retreat_infix I a seg
  obtain ⟨rs,p,n,e⟩ := downs I a x y xs
  refine ⟨rs,p,?_,?_⟩
  · rw [request_size]
    omega
  rw [e]
  grind

theorem route_guarantee [DecidableEq V] (p : Pieces x y rs (steps x y xs))
    (le : (steps x y xs).length ≤ n) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ w, I.d x w ≤ U) (acc : 0 < k) :
    let qs := requests x y rs
    let ts := paths I A lam qs n k
    let N := I.vertices.length
    let bs := eligible (Growth.run I A lam).periods qs
    Paired qs ts ∧
    total (metric I) (arcs ts) - rebate bs ts ≤
      objective (metric I) bs 1 (steps x y xs) + (N:Rat)*U/(k:Rat) ∧
    (arcs ts).length ≤ iterations qs n k * (qs.length * (n+1)) + 3*N*N*N := by
  intro qs ts N bs
  obtain ⟨comp,served,eq⟩ := p.comparison I bs le
  obtain ⟨paired,cost,count⟩ := paths_spec I fixed pos bound acc served
  refine ⟨paired,?_,count⟩
  rw [← eq]
  exact cost

end Orienteering.Discount.Carve.Scales
