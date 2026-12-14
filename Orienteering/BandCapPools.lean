import Orienteering.BandCapCost

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks
open Scales Poly
namespace Band
variable {E q slots : Nat} (s : Scales slots (variationFactor q) E)

/-- Number of endpoint calls and calls to the interpolation routine
with a pair of loop lists and a reserve list, summed over all prices. -/
def combinations (I : Instance V) (A : V → Bool) (cfg : Scheme V)
    (js : List Job) (limit η : Rat) (m : Nat) :=
  Param.visits (fun lr : Rat × Rat =>
    let l := (pool I A cfg lr.1).length
    let r := (pool I A cfg lr.2).length
    let b := (bank I A cfg lr.1 lr.2).length
    (l+r)+1+l*(r*b)) (neighbors (grid js limit η m))

def togetherBound (N small large : Nat) :=
  let p := poolBound N small
  (p+p)+1+p*(p*bankBound N large)

theorem together_poly (small large : Nat) : Poly fun N => togetherBound N small large := by
  have p := (Reserve.fixed_power small).plus (constant 1)
  have b := (Reserve.fixed_power large).plus (Reserve.fixed_power large)
  exact ((p.plus p).plus (constant 1)).plus (p.times (p.times b))

theorem combinations_le (I : Instance V) (A : V → Bool) (cfg : Scheme V)
    (limit η : Rat) (m : Nat) :
    combinations I A cfg [job I A] limit η m ≤ Precision.limitCount I.vertices.length m *
      togetherBound I.vertices.length cfg.small cfg.large := by
  let js := [job I A]
  refine Nat.le_trans (Param.visits_bound ?_)
    (Nat.mul_le_mul_right _ (Nat.le_trans (neighbor_length _) (Precision.limit_count I A limit η m)))
  rintro ⟨l,r⟩ pair
  have step := neighbor_pair.mp pair
  obtain ⟨ls,rs,eq⟩ := step
  have lo : 0 ≤ l := grid_nonneg l (by rw [eq]; simp : l ∈ grid js limit η m)
  have hi : 0 ≤ r := grid_nonneg r (by rw [eq]; simp : r ∈ grid js limit η m)
  have left := pool_bound I A cfg lo
  have right := pool_bound I A cfg hi
  have banks := bank_bound I A cfg lo hi
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add left right) 1)
    (Nat.mul_le_mul left (Nat.mul_le_mul right banks))

end Band

end Orienteering.Discount.Carve
