import Orienteering.BinaryMarkedRows

namespace Orienteering.Binary

namespace Marked
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}
open Discount

open Evaluation (counted_poly)
theorem close_poly (pn : Poly n) (pj : Poly j) (N : Nat) :
    Poly fun i => Evaluation.closeCost (n i) (j i) N :=
  let y := pn.plus (constant 1)
  let u := (constant 3).times pn
  let b := Flow.room_poly pn
  let r := (((constant 16).times y).plus ((constant 2).times pj)).plus (constant 64)
  let a := ((y.times (((constant 2).times r).plus (constant 32))).plus
    (Discount.Recovery.Rounding.bridge_poly u)).plus ((constant 12).times y)
  let s := ((composed Meter.limit_poly pn).plus (counted_poly b a)).plus
    (((constant 32).times ((u.plus b).plus (constant 1))).times y)
  let g := ((s.plus (triple_poly pn b b)).plus (composed (Evaluation.systems_poly N) pn)).plus
    (constant 6)
  (g.plus (counted_poly (composed (Reserve.fixed_power N) pn) (counted_poly (constant N)
    ((constant 12).times ((((constant 2).times pn).plus (constant 4)).plus (constant 1)))))).plus
    (constant 4)

theorem entries_poly (pn : Poly n) (pk : Poly k) (pb : Poly b) (N : Nat) :
    Poly fun i => Marks.entriesCost (k i) (b i) (n i) N :=
  let a := pk.plus (constant 1)
  let c := Marks.weightWidth_poly pk pb
  let v := Marks.memberCost_poly pk
  let y := (constant 100).plus pk
  let z := (Mixing.overhead_poly pk c v).times (((Reserves.slicesCost_poly pk y c v).plus
    (close_poly pn v N)).plus (constant 4))
  let rings := (((Forest.produce_poly pk pb).plus (timesCost_poly y (constant 0))).plus z).plus
    (constant 8)
  let opts := ((Marks.bestCost_poly pk pb pn pk).plus rings).plus
    (((constant 16).times a).times ((composed (Reserve.fixed_power N) pn).plus (constant 1)))
  (((Geometry.chooseCost_poly pk (Marks.band_poly pk)).plus ((constant 16).times a)).plus
    opts).plus ((constant 12).times a)

theorem apply_poly (pk : Poly k) (pc : Poly c) (pl : Poly l) (ph : Poly h)
    (pn : Poly n) (pj : Poly j) (pm : Poly m) :
    Poly fun i => applyCost (k i) (c i) (l i) (h i) (n i) (j i) (m i) :=
  let r := Mixing.journalCost_poly pc pn
  let t := Flow.increments_poly pk pc
  let y := Flow.room_poly pk
  let path := (Marks.clipCost_poly pk pc y pl ph).plus
    ((constant 12).times (((constant 4).times ph).plus (constant 1)))
  let f := ((Mixing.factor_poly pk pn pc pm pk pj).plus path).plus
    (Marks.transitCost_poly pk pc y pl ph)
  ((((r.plus r).plus t).plus t).plus
    ((Mixing.overhead_poly pk pc pj).times ((f.plus (constant 1)).times pn))).plus (constant 16)

end Marked

end Orienteering.Binary
