import Orienteering.BinaryGeometryScanPoly

namespace Orienteering.Binary

namespace Geometry
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c j t w n h i m l s p : Nat → Nat}

theorem localCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pt : Poly t)
    (pn : Poly n) (d : Nat) :
    Poly fun x => localCost (w x) (c x) (j x) (t x) (n x) d :=
  let pi := usableCost_poly pw pc pj pt (constant d)
  let pu := focusCost_poly (focusCost_poly pc pj) pi
  imposeCost_poly pw pu (coordCost_poly pw pc pj pt (constant d)) pt pn d

theorem makeCost_poly (pw : Poly w) (pk : Poly k) (pj : Poly j) (ph : Poly h) (pt : Poly t) (d : Nat) :
    Poly fun x => makeCost (w x) (k x) (j x) (h x) (t x) d :=
  let pc := read_poly pk
  let pi := usableCost_poly pw pc pj pt (constant d)
  tableCost_poly pk (localCost_poly pw pc pj pt pk d) (rewardCost_poly pc pj ph pi)

theorem needed_poly (par : Parameters) (pk : Poly k) : Poly fun x => needed par (k x) :=
  let s := pk.plus (constant (depth par.M par.K par.C))
  let r := ((((((pk.plus (constant 32)).plus s).plus (constant 1)).plus
    ((constant par.K).plus pk)).plus (constant 1)).plus ((constant 4).plus pk)).plus (constant 1)
  (((outerWidth_poly pk pk).plus (bandWidth_poly pk)).plus
    (distanceWidth_poly pk (2*par.M))).plus r

theorem filterCost_poly (par : Parameters) (pk : Poly k) (pw : Poly w) :
    Poly fun x => filterCost par (k x) (w x) :=
  trimCost_poly pw (read_poly pk) (constant 0) (constant 0) (constant _) (constant _)

theorem prepCost_poly (par : Parameters) (pk : Poly k) (pw : Poly w) :
    Poly fun x => prepCost par (k x) (w x) :=
  let f := filterCost_poly par pk pw
  let s := makeCost_poly pw pk f (ownerCost_poly pk) (constant 0) (2*par.M)
  let a := chooseCost_poly pk (ownerCost_poly ((pk.plus (constant par.M)).plus (constant par.U)))
  let i := usableCost_poly pw (read_poly pk) f (constant 0) (constant (2*par.M))
  let r := coordCost_poly pw (read_poly pk) f (constant 0) (constant (2*par.M))
  let d := permitCost_poly pw r (constant 0) (constant (2*par.M)) pk
  let z := visit_poly (constant par.M) (gapCost_poly pw r (constant 0) pk)
  let b := restoreCost_poly i f pk
  let u := (constant 32).times (((constant (par.M*par.M+par.M+par.U)).plus pk).plus (constant 1))
  (((((s.plus a).plus d).plus z).plus b).plus u)
end Geometry

end Orienteering.Binary
