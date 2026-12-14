import Orienteering.CarveOutput
import Orienteering.SeriesPolynomial
import Orienteering.SeriesRatesPoly
import Orienteering.ParamCount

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

namespace Precision

open Loops.Accuracy Poly

theorem factor_poly (M k : Nat) : Poly (fun N => factor N M k) := by
  have e : Poly price := ((constant 3).times input).times input
  have c : Poly debit := (input.plus (constant 1)).plus ((constant 4).times e)
  have t : Poly timed := ((constant 6).times e).plus input
  have h : Poly (fun N => tasks N M k) := ((((constant M).times input).plus (constant M)).plus
    ((constant k).times (((constant 2).times input).plus (constant 4)))).plus
    ((constant 6).times input) |>.plus (constant 1)
  have a : Poly (fun N => early N (tasks N M k)) :=
    (((constant 4).times (h.plus (constant 2))).times ((constant 2).times e)).plus
    (((constant 2).times (h.plus (constant 6))).times t)
  have base := (constant 4).times (input.times c)
  have sw : Poly (fun N => adjust N (tasks N M k)) :=
    (base.plus ((constant 2).times a)).plus
      ((((constant 2).times h).plus (constant 4)).times ((constant 2).times e))
  have z : Poly endCost := (base.plus ((constant 4).times ((constant 2).times e))).plus
    ((constant 8).times e)
  have costs := (((constant 32).times e).plus ((constant (8*M)).times e)).plus base
  exact (((constant 1).plus costs).plus (sw.plus z)).plus
    ((input.plus (constant 1)).times ((constant 2).plus base))

theorem ticks_poly (M k E q : Nat) : Poly (fun N => ticks N M k E q) :=
  (constant (spanUnits q)).times ((constant E).times (factor_poly M k))

theorem rounds_poly (M k E q : Nat) :
    Poly (fun N => rounds N (ticks N M k E q)) :=
  (((constant 2).times input).times (ticks_poly M k E q)).plus (constant 1)

def limitCount (N m : Nat) := gridCount (N+m+1)

theorem limit_poly {f : Nat → Nat} (h : Poly f) : Poly (fun N => limitCount N (f N)) :=
  composed grid_poly ((input.plus h).plus (constant 1))

theorem limit_count (I : Instance V) (A : V → Bool) (limit η : Rat) (m : Nat) :
    (grid [job I A] limit η m).length ≤ limitCount I.vertices.length m := by
  apply grid_count
  refine ⟨by simp,by omega,?_⟩
  intro j mem
  obtain rfl := List.mem_singleton.mp mem
  change I.vertices.length ≤ _
  omega

end Precision

end Orienteering.Discount.Carve
