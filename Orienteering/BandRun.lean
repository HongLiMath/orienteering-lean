import Orienteering.BandCost

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Transport Poly
variable [DecidableEq V] {A : V → Bool} {p : Nat} {lam : Rat}

/-- One entry for every trial, in the order of the input table. -/
def runTable (I : Instance V) (x y : V) (k p : Nat) (A : V → Bool) (lam : Rat) :=
  (demands I x y k).map fun ds => (ds,paths I A lam ds I.vertices.length p)

theorem table_covers (room : 0 < k) (low : t < R) (nd : (route x y xs).Nodup)
    (rad : Grid.Maximum I a (Grid.pairs (route x y xs)) R) :
    ∃ rs, Packed I a R t k (route x y xs) rs ∧ R ≤ span I rs ∧
      ((k:Rat)*t ≤ span I rs ∨ CoversPairs I a R (significant I a t (route x y xs)) rs) ∧
      ∀ (A : V → Bool) (lam U : Rat) (p : Nat), A x = true → 0 ≤ lam →
        (∀ w, I.d x w ≤ U) → 0 < p →
        ∃ ts, (requests x y rs,ts) ∈ runTable I x y k p A lam ∧
          Paired (requests x y rs) ts ∧
          2*(I.d a y - I.d a x) + span I rs ≤ 2*total (metric I) (arcs ts) ∧
          let bs := eligible (Growth.run I A lam).periods (requests x y rs)
          total (metric I) (arcs ts) - rebate bs ts ≤
            objective (metric I) bs 1 (steps x y xs) + (I.vertices.length:Rat)*U/(p:Rat) := by
  obtain ⟨rs,_,m,h,g,c,f⟩ := global_flow room low nd rad
  refine ⟨rs,h,g,c,?_⟩
  intro A lam U p fixed pos bd acc
  obtain ⟨pair,gain,price,_⟩ := f A lam U p fixed pos bd acc
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,pair,gain,price⟩

/-- The direct edge for each demand provides a comparison even in a row
which will never be used to certify the desired quota. -/
theorem row_bound (m : qs ∈ demands I x y k) (fixed : A x = true)
    (pos : 0 ≤ lam) (bound : ∀ w, I.d x w ≤ H) (acc : 0 < p) :
    let n := I.vertices.length
    let ts := paths I A lam qs n p
    let e := (2*k+1)*(n+1)
    let rounds := p * (p * ((e+2)*(e+2)))
    iterations qs n p + (arcs ts).length ≤ rounds + (rounds*e + 3*n*n*n) := by
  intro n ts e rounds
  have one : 1 ≤ n := List.length_pos_of_mem (I.complete x)
  have cmp := Completion.Restricted.Series.direct one qs
  have len := (paths_spec I fixed pos bound acc cmp).2.2
  have cap := Nat.mul_le_mul_right (n+1) (demand_width m)
  have w := Nat.add_le_add_right cap 2
  have it : iterations qs n p ≤ rounds :=
    Nat.mul_le_mul_left p (Nat.mul_le_mul_left p (Nat.mul_le_mul w w))
  exact Nat.add_le_add it (Nat.le_trans len (Nat.add_le_add (Nat.mul_le_mul it cap) (Nat.le_refl _)))

end Orienteering.Discount.Carve.Band
