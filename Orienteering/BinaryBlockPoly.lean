import Orienteering.BinaryFlowInput

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}

theorem piece_poly (a : Poly k) (u : Poly w) :
    Poly fun i => pieceCost (k i) (w i) :=
  let t := (less_poly (u.plus (constant 1))).plus (constant 6)
  let r := ((constant 4).times (a.plus (constant 1))).times (Forest.scan_poly a u)
  (t.plus r).plus (constant 10)

theorem increments_poly (a : Poly k) (u : Poly w) :
    Poly fun i => incrementsCost (k i) (w i) :=
  many_poly ((constant 3).times a) (visit_poly u (piece_poly a u)) u

theorem inspect_poly (a : Poly k) (e : Poly n) :
    Poly fun i => inspectCost (k i) (n i) :=
  let d := a.plus (constant 1)
  let r := ((constant 32).times d).times (((a.times a).plus a).plus (constant 1))
  ((e.plus (d.times d)).plus (constant 1)).times (r.plus (constant 24))

theorem room_poly (a : Poly k) : Poly fun i => Evaluation.frameRoom (k i) :=
  ((constant 3).times a).times a

theorem blocks_poly (a : Poly k) (u : Poly w) (e : Poly n) :
    Poly fun i => blocksCost (k i) (w i) (n i) :=
  let d := room_poly a
  let z := (d.times (inspect_poly a e)).plus ((constant 8).times ((e.plus d).plus (constant 1)))
  ((increments_poly a u).plus z).plus (constant 6)

theorem sum_poly (a : Poly w) (u : Poly m) (e : Poly c) :
    Poly fun i => sumCost (w i) (m i) (c i) :=
  let d := add_poly (a.plus (constant 1))
  (u.times ((e.plus d).plus (constant 6))).plus (constant 1)

theorem counter_poly (a : Poly k) : Poly fun i => unaryCost (k i) :=
  let s := a.plus (constant 1)
  ((constant 12).times s).times s

end Flow

end Orienteering.Binary
