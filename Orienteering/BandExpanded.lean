import Orienteering.BandSpliceScan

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

namespace Expanded
open Refine Poly

def schedule (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  Whole.schedule I a R x y k ++ Sweep.schedule I x y R k

def bound (k n : Nat) := Whole.bound k n + Sweep.bound k n

theorem bound_poly (k : Nat) : Poly (bound k) :=
  (Whole.bound_poly k).plus (Sweep.bound_poly k)

theorem schedule_le (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    (schedule I a R x y k).length ≤ bound k I.vertices.length := by
  rw [schedule,List.length_append]
  exact Nat.add_le_add (Whole.schedule_le I a R x y k) (Sweep.schedule_le I x y R k)

theorem schedule_short (mem : xs ∈ schedule I a R x y k) : xs.length ≤ I.vertices.length := by
  rcases List.mem_append.mp mem with m | m
  · exact Whole.schedule_short m
  exact Sweep.schedule_short m

def scan (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  Whole.scan I a R x y k + Sweep.scan I x y R k

def scanBound (k n : Nat) := Whole.scanBound k n + Sweep.scanBound k n

theorem scan_le (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    scan I a R x y k ≤ scanBound k I.vertices.length :=
  Nat.add_le_add (Whole.scan_le I a R x y k) (Sweep.scan_le I x y R k)

theorem scan_poly (k : Nat) : Poly (scanBound k) :=
  (Whole.scan_poly k).plus (Sweep.scan_poly k)

end Expanded

end Whole

end Orienteering.Discount.Carve.Band.Boundary
