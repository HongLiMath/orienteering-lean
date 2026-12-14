import Orienteering.RecoveryPair

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Paths
open Recovery.Pairing

def rounded (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V) (h : Nat)
    (g : Growth.Record V) :=
  let bs := Zone.pool J Z g.periods ds
  let n := J.vertices.length
  let L := Zone.limit ds.length n h (cap J x) bs
  let tree : Wood V := ⟨g.last.rep,Growth.edges g⟩
  Discount.flow J tree (Zone.charged J Z L) bs ds n h

def paths (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V) (h : Nat)
    (g : Growth.Record V) :=
  Recovery.Pairing.pair (rounded J x Z ds h g) ds

theorem paths_eq (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V) (h : Nat)
    (g : Growth.Record V) :
    (paths J x Z ds h g).out = Shared.routeFrom J x Z ds h g := by
  rw [paths,pair_eq]
  rfl

def rawCost (k h n : Nat) :=
  let e := (2*k+1)*(n+1)
  h*(h*((e+2)*(e+2)))*e+3*n*n*n

theorem rounded_le (J : Instance V) (Z : Zone V) (pin : A x) (lp : 0 ≤ l) (pp : 0 < h)
    (len : ds.length ≤ 2*k+1) :
    (rounded J x Z ds h (Growth.run J A l)).length ≤ rawCost k h J.vertices.length := by
  let n := J.vertices.length
  let fs := (Growth.run J A l).periods
  let bs := Zone.pool J Z fs ds
  let L := Zone.limit ds.length n h (cap J x) bs
  have hist := (record J A lp).1
  have rp : ∀ e, 0 ≤ residual (metric J) bs e := Zone.positive hist Z ds
  have mp : 0 ≤ L := Zone.limit_pos _ _ _ (Rat.le_trans (J.nonneg x x) (cap_bound J x x)) pp
  have np : ∀ e, 0 ≤ residual (Zone.charged J Z L) bs e := by
    intro e
    rw [Zone.difference]
    have := rp e
    split <;> grind
  have one : 1 ≤ n := List.length_pos_of_mem (J.complete x)
  have cmp := Growth.Completion.Restricted.Series.direct one ds
  have size := (flow_spec J (Zone.price_support J pin lp Z ds L)
    (Zone.nested hist ds Z) (Zone.avoid J Z fs ds) np pp cmp).2.2
  have count : bs.length ≤ 3*n*n :=
    Nat.le_trans (List.length_filter_le ..) (eligible_bounds hist pin (cap_bound J x) ds).1
  have scaled := Nat.mul_le_mul_right (n+1) len
  have w := Nat.add_le_add_right scaled 2
  have it := Nat.mul_le_mul_left h (Nat.mul_le_mul_left h (Nat.mul_le_mul w w))
  exact Nat.le_trans size (Nat.add_le_add (Nat.mul_le_mul it scaled) (Nat.mul_le_mul_right n count))

end Paths
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
