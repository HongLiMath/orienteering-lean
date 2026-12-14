import Orienteering.BandAxisReadyStrip

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Calibration
open Carve RouteTable Subdivision
variable {b : V} {R R' γ ε fee : Rat} {c : Parameters} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}
  {area : Area I a R} {lo hi : Strip.State V} {o : List V}

open Series.Landmarks
open Carve.Band.Boundary
variable {s : Choice} {j : Mode} {pos : 0 < R}


def draft (s : Choice) (I : Instance V) [DecidableEq V] (a b : V)
    (j : Mode) (pos : 0 < R) : Draft (Node V (stepsize s)) :=
  inner (config s) I a b (stepsize s) (s.mesh R) (widthOf R j) (radiusOf R j)
    (valid s j pos).nn

def error (s : Choice) (R : Rat) (j : Mode) :=
  Subdivision.slack (config s) (s.mesh R) (radiusOf R j)

def Serves (s : Choice) (I : Instance V) [DecidableEq V] (a b : V)
    (j : Mode) (pos : 0 < R) (area : Area I a R) (x y : V) (o : List V) :=
  ∀ lo hi, Strip.loc a b lo = x → Strip.loc a b hi = y →
    Strip.Inside I a lo hi (route x y o) →
    RouteTable.funded I a b (draft s I a b j pos) (RouteTable.steps I (stepsize s))
      R (error s R j) area lo hi (route x y o)

def Wins (s : Choice) (I : Instance V) [DecidableEq V] (a b : V)
    (j : Mode) (pos : 0 < R) (x y : V) (o : List V) :=
  ∀ area, Serves s I a b j pos area x y o

theorem unmarked (h : Data s I a R x y o) (j : Mode) (ne : j ≠ .regular)
    (skip : ¬ area.marks (route x y o)) :
    Serves s I a b j h.pos area x y o := by
  intro lo hi src dst ok
  have pos := h.pos
  have np := Rat.le_of_lt pos
  have sc := valid s j pos
  apply simple_strip sc np (first_min s) (by grind) (fine (accuracy s pos) sc.ap)
    src dst ok h.w (h.nets j) _ skip
  rw [(high j ne R).1]
  exact (refined_strip np h.w _).1

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
