import Orienteering.BinaryGridFlows

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops

theorem start_poly (s : Poly k) (v : Poly b) (h : Poly c) (d : Poly N)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => startCost (k i) (b i) (c i) (N i) (l i) (n i) (j i) :=
  let r := Forest.capacity_poly s (constant 0) v ((constant 3).times s)
  let w := input_width_poly s r h d a u t
  let z := fractional_poly s w (room_poly d) u a t
  ((opening_poly s v h d a u t).plus z).plus (constant 6)

theorem on_grid_poly (s : Poly k) (d : Poly N) (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => onGridCost (k i) (N i) (l i) (n i) (j i) :=
  let y := start_poly s (Forest.grid_width_poly s) s d a u t
  let z := visit_poly (composed Param.grid_poly s) ((y.plus y).plus (constant 6))
  ((composed Forest.pairs_poly s).plus z).plus (constant 6)

end Flow

end Orienteering.Binary
