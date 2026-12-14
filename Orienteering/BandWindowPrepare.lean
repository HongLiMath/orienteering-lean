import Orienteering.BandWindowRecords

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
namespace Windows
open Scales Growth.Completion.Restricted.Series.Landmarks
variable {q E slots extra : Nat}
open Growth.Completion.Restricted.Series Growth.Cuts Reserve
variable (sc : Scales slots (variationFactor q) E)

/-- The very same rows used by the local library, with both records
retained even if the two multipliers are equal. -/
def prepare (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions sc.fineDepth))) :=
  let d := sc.fineDepth
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  let f := e.region sc c.metric c.a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N sc.maximum (4*sc.budget) E q
  let η := Precision.unit N sc.maximum (4*sc.budget) (Scales.tolerance E R)
  records f.J e.fixed ((spanUnits q:Rat)*R) η m

theorem prepare_eq (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions sc.fineDepth))) :
    let d := sc.fineDepth
    let c := clip (subdivide I (subdivisions d)) (.inl a) e.x q R
    let f := e.region sc c.metric c.a d R
    (prepare sc I a R e).out = (Band.comparisons sc I a R e).map (capture f.J e.fixed) := by
  exact records_eq ..

def prepareCost (N : Nat) :=
  let v := nodes (subdivisions sc.fineDepth) N
  recordCost v (Precision.ticks v sc.maximum (4*sc.budget) E q)

theorem prepareCost_poly : Poly (prepareCost sc) :=
  composed (f:=fun v => recordCost v (Precision.ticks v sc.maximum (4*sc.budget) E q))
    (g:=nodes (subdivisions sc.fineDepth)) (recordCost_poly (Precision.ticks_poly ..)) (node_poly _)

theorem prepare_le (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions sc.fineDepth))) :
    (prepare sc I a R e).work ≤ prepareCost sc I.vertices.length := by
  let d := sc.fineDepth
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  let f := e.region sc c.metric c.a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N sc.maximum (4*sc.budget) E q
  let η := Precision.unit N sc.maximum (4*sc.budget) (Scales.tolerance E R)
  have vertices : f.J.vertices.length = nodes n I.vertices.length := all_length I n
  refine Nat.le_trans (records_le f.J e.fixed ((spanUnits q:Rat)*R) η m) ?_
  unfold m N
  rw [vertices]
  exact Nat.le_refl _

end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
