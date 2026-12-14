import Orienteering.BandInterpolate
import Orienteering.CarveDescentCost

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Transport Growth.Completion.Restricted.Series.Landmarks
variable [DecidableEq V] {q d E extra : Nat}

/-- For a fixed k neither the candidate requests nor their number depend on
the comparison. The witness in the list can be used at every price. -/
theorem global_flow (room : 0 < k) (low : t < R)
    (nd : (route x y xs).Nodup) (rad : Grid.Maximum I a (Grid.pairs (route x y xs)) R) :
    let n := I.vertices.length
    ∃ rs ∈ choices I k, requests x y rs ∈ demands I x y k ∧
      Packed I a R t k (route x y xs) rs ∧ R ≤ span I rs ∧
      ((k:Rat)*t ≤ span I rs ∨ CoversPairs I a R (significant I a t (route x y xs)) rs) ∧
      ∀ (A : V → Bool) (lam U : Rat) (p : Nat), A x = true → 0 ≤ lam →
        (∀ w, I.d x w ≤ U) → 0 < p →
        let ds := requests x y rs
        let ts := paths I A lam ds n p
        let bs := eligible (Growth.run I A lam).periods ds
        Paired ds ts ∧
        2*(I.d a y - I.d a x) + span I rs ≤ 2*total (metric I) (arcs ts) ∧
        total (metric I) (arcs ts) - rebate bs ts ≤
          objective (metric I) bs 1 (steps x y xs) + (n:Rat)*U/(p:Rat) ∧
        (arcs ts).length ≤ iterations ds n p * (ds.length * (n+1)) + 3*n*n*n := by
  intro n
  obtain ⟨rs,m,j,pieces,pack,big,cover⟩ := global_pairs low room rad
  refine ⟨rs,m,j,pack,big,cover,?_⟩
  intro A lam U p fixed pos bound acc ds ts bs
  obtain ⟨pair,cost,size⟩ := Scales.route_guarantee pieces (Scales.steps_le I nd) fixed pos bound acc
  exact ⟨pair,pack.fixed_flow rad.bound pair,cost,size⟩

end Orienteering.Discount.Carve.Band
