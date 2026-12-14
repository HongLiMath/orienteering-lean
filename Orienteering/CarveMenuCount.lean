import Orienteering.CarveLineBound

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

namespace WindowData

variable {f : Region V} {B E : Nat} {R : Rat}

theorem menu_count
    (w : WindowData f x y xs [(x,y)] g (Scales.tolerance E R) κ b n M Z P A gs links walks)
    (cover : limit ≤ (m:Rat)*η)
    (diam : ∀ z, f.J.d x z ≤ limit) (pn : 1 ≤ n) (gp : 0 < g)
    (ratio : κ = (K:Rat)*g)
    (edge : 2*g+4*f.t+2*(b+f.t)+4*(b+f.t) ≤ κ)
    (earn : g ≤ 2*g-2*(b+f.t)-4*(b+f.t))
    (pos : 0 < R) (ep : 256 ≤ E) (dist : f.J.d x y = R) (unit : (B:Rat)*g = R)
    (cheap : total (metric f.J) links ≤ Scales.tolerance E R)
    (width : κ ≤ Scales.tolerance E R)
    (time : f.t ≤ Scales.tolerance E R)
    (clock : ((Z.length+cutoff (stock g f.base (stockUnits M B) K) P:Nat):Rat)*f.t ≤
      Scales.tolerance E R)
    (rates : Precision.Rates f.J.vertices.length M (4*stockUnits M B) (Scales.tolerance E R) η) :
    let js := [job f.J A]
    let p := Precision.rounds f.J.vertices.length m
    let cfg := stock g f.base (stockUnits M B) K
    let plan := onePlan f.origin x y
    let layout := oneLayout x y gs links [(x,y)]
    (whole f.J A plan cfg η limit m n p js layout).length ≤
      Precision.limitCount f.J.vertices.length m *
        combinedBound f.J.vertices.length M M M m (4*stockUnits M B)
          (4*cash (stockUnits M B) K) := by
  let js := [job f.J A]
  have ready (l r : Rat) (pair : Consecutive (grid js limit η m) l r) :=
    w.precise (B := B) ⟨List.mem_singleton_self _,pair,w.fixed,rates.nn,cover,diam⟩ pn gp ratio edge earn
      pos ep dist unit cheap width time clock rates
  have ok := fun l r h => (ready l r h).1
  have u := w.service.size
  have v := Precision.number_groups w.service.localJobs
  refine Nat.le_trans (whole_size ok).1 (Nat.mul_le_mul (Precision.limit_count ..) ?_)
  apply Precision.monotone
  · rw [Layout.units,groups_eq]; omega
  · rw [groups_eq]; omega
  · rw [links_eq]; omega

end WindowData

end Orienteering.Discount.Carve
