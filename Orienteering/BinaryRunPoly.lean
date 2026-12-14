import Orienteering.BinaryRunCost

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}


theorem slots_poly (h : Poly f) : Poly fun i => slots (f i) :=
  let p := h.plus (constant 1)
  p.times p

theorem pick_poly (w : Poly f) (h : Poly g) :
    Poly fun i => pickRate (f i) (g i) :=
  (((constant 4).times h).plus (less_poly (w.plus (constant 1)))).plus (constant 16)

theorem gather_poly {j : Nat → Nat} (w : Poly f) (h : Poly g) (u : Poly j) :
    Poly fun i => gatherRate (f i) (g i) (j i) :=
  (u.times (pick_poly w h)).plus (constant 7)

theorem grow_poly (w : Poly f) (h : Poly g) :
    Poly fun i => growRate (f i) (g i) :=
  let p := (constant 4).times (((h.times h).plus h).plus (constant 2))
  (((add_poly (w.plus (constant 1))).plus p).plus ((constant 2).times h)).plus (constant 8)

theorem expand_poly (w : Poly f) (h : Poly g) :
    Poly fun i => expandCost (f i) (g i) :=
  let m := slots_poly h
  (((m.times (grow_poly w h)).plus (constant 1)).plus ((constant 4).times m)).plus (constant 3)

theorem round_poly (w : Poly f) (h : Poly g) :
    Poly fun i => roundCost (f i) (g i) :=
  let m := slots_poly h
  ((expand_poly w h).plus ((m.times (gather_poly w h (m.plus m))).plus (constant 1))).plus
    (constant 6)

theorem run_poly (w : Poly f) (h : Poly g) :
    Poly fun i => runCost (f i) (g i) :=
  let m := slots_poly h
  let r := (h.times (round_poly w h)).plus (constant 4)
  let s := ((h.plus (constant 1)).times (gather_poly w h m)).plus (constant 1)
  let p := (constant 16).times (((m.plus h).plus h).plus (constant 1))
  ((r.plus s).plus p).plus (constant 8)

end Orienteering.Binary
