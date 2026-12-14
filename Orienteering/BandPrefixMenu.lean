import Orienteering.BandPrefixSingle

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
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

/-- Each pair records a guaranteed reward and the extra cost above
the direct distance and the common error. Only the proof uses this
list. All the underlying walks occur in the original trial. -/
def leaves (I J : Instance V) (x y : V) (B : V → Bool) (l : Rat)
    (H : Pairs V) (u : V) (front : List V) : List (Rat × Rat) :=
  (loop H u front).flatMap fun p =>
    (views J x y B l p.1 p.2).map fun d =>
      (value J d.1,leafFee I J x y u l front d)

def parts (vs : List V) := (List.range (vs.length+1)).map (fun j => vs.take j)

omit [DecidableEq V] in
theorem parts_spec : front ∈ parts vs ↔ ∃ back, vs = front ++ back := by
  constructor
  · intro m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact ⟨vs.drop j,(List.take_append_drop j vs).symm⟩
  rintro ⟨back,rfl⟩
  exact List.mem_map.mpr ⟨front.length,List.mem_range.mpr (by simp; omega),by simp⟩

def pairOffers (I J : Instance V) (x y : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (lr : Rat × Rat) :=
  let H := rowArcs J x B M ds m lr.1
  let G := rowArcs J x B M ds m lr.2
  let vs := order J x y B H G lr.2
  (I.vertices.filter B).flatMap fun u =>
    (parts vs).flatMap fun front => leaves I J x y B lr.1 H u front

def menu (I : Instance V) (R : Rat) (x y : V) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y []
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  let rs := rates J B x m
  (rs.map fun r => (f r,4*r*(f r-reward I x y []))) ++
    (neighbors rs).flatMap (pairOffers I J x y B M ds m)

def ceiling (I : Instance V) (a : V) (R : Rat) (x y : V) :=
  Growth.peak Prod.fst ((menu I R x y).filter fun e => decide (e.2 ≤ allowance I a x y R))

theorem ceiling_ge (m : entry ∈ menu I R x y) (le : entry.2 ≤ allowance I a x y R) :
    entry.1 ≤ ceiling I a R x y :=
  Growth.peak_ge Prod.fst (List.mem_filter.mpr ⟨m,decide_eq_true le⟩)

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
