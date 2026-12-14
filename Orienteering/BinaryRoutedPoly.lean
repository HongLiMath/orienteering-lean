import Orienteering.BinaryRoutedGrid

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops

theorem conclude_poly (s : Poly k) (v : Poly b) (h : Poly c) (d : Poly N)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => concludeCost (k i) (b i) (c i) (N i) (l i) (n i) (j i) :=
  let r := Forest.capacity_poly s (constant 0) v ((constant 3).times s)
  let w := input_width_poly s r h d a u t
  let z := Rounding.pair_poly s w (room_poly d) u a t
  let y := z.plus ((constant 6).times ((constant 3).times u))
  (y.plus ((constant 4).times (s.plus (constant 1)))).plus (constant 10)

theorem zone_poly (s : Poly k) (v : Poly b) (h : Poly c) (d : Poly N)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => zoneCostBound (k i) (b i) (c i) (N i) (l i) (n i) (j i) :=
  ((start_poly s v h d a u t).plus (conclude_poly s v h d a u t)).plus (constant 4)

theorem routes_grid_poly (s : Poly k) (d : Poly N) (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => routesGridCost (k i) (N i) (l i) (n i) (j i) :=
  let y := zone_poly s (Forest.grid_width_poly s) s d a u t
  let z := visit_poly (composed Param.grid_poly s) ((y.plus y).plus (constant 6))
  ((composed Forest.pairs_poly s).plus z).plus (constant 6)
end Flow

end Orienteering.Binary
