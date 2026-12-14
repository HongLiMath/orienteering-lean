import Orienteering.BinaryMarkTransit

namespace Orienteering.Binary

namespace Marks
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}
open Evaluation (appendCost)
theorem chainCost_poly (a : Poly m) : Poly fun i => chainCost (m i) :=
  let b := a.plus ((constant 2).times a)
  let z := a.plus a
  let f := (constant 16).times ((((a.plus b).plus b).plus z).plus (constant 1))
  (((constant 1).plus (a.times (Evaluation.extend_rate_poly a))).plus f).plus (z.plus (constant 1))

theorem unpaidCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) :
    Poly fun i => unpaidCost (k i) (n i) (m i) :=
  let pc := (Geometry.chooseCost_poly pk (find_time_poly pk)).plus (constant 2)
  ((Geometry.chooseCost_poly pn pc).plus (Geometry.chooseCost_poly
    pn (((Geometry.chooseCost_poly pm (incidentCost_poly pk)).plus
    pc).plus (constant 4)))).plus (constant 6)

theorem orderCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => orderCost (k i) (b i) (n i) (m i) :=
  let pc := profitCost_poly pk pb pn pm
  (cmpCost_poly (profitWidth_poly pk pb pn pm) pc pc).plus
    ((constant 24).times (pm.plus (constant 1)))

theorem addToCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => addToCost (k i) (b i) (n i) (m i) :=
  ((((unpaidCost_poly pk pn pm).plus ((pm.times (orderCost_poly
    pk pb pn pm)).plus (constant 1))).plus ((constant 16).times
    (pm.plus (constant 1)))).plus (chainCost_poly pm)).plus (constant 4)

theorem swapCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => swapCost (k i) (b i) (n i) (m i) :=
  let pa := addToCost_poly pk pb pn pm
  Evaluation.append_poly (Evaluation.append_poly pa ((constant 16).times (pm.plus (constant 1)))) pa

theorem transitCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pj : Poly j) (ph : Poly h) :
    Poly fun i => transitCost (k i) (b i) (n i) (j i) (h i) :=
  let pc := clipCost_poly pk pb pn pj ph
  let pr := swapCost_poly pk pb pn ((constant 8).times ph)
  (((((pivotCost_poly pk pb pn pj ph).plus pc).plus pc).plus
    (constant 12)).plus (Evaluation.append_poly pr pr)).plus (constant 4)

end Marks

end Orienteering.Binary
