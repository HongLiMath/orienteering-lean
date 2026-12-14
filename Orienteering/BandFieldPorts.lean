import Orienteering.BandFieldFronts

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
namespace Fields
open Growth.Completion.Restricted.Series Growth.Cuts Growth.Param.PriceGrid
variable {jobs : List Job} {d : Rat} {T : Nat → Nat}

open Accuracy (times)
def ports (I : Instance V) (a : V) (γ d η : Rat) (m : Nat) :
    Meter.Result (List (Loops.Port V)) :=
  let n := I.vertices.length
  let p := expandRows (fromPair I a γ d η m) (pairsOf I.vertices I.vertices)
  ⟨p.out,p.work+8*(n+1)*(n+1)⟩

def portCost (n : Nat) :=
  expandCost (n*n) (pairCost n (times n)) (portsBound n (times n)) + 8*(n+1)*(n+1)

theorem ports_eq (I : Instance V) (a : V) (γ d η : Rat) (m : Nat) :
    (ports I a γ d η m).out = cutPorts I a γ d η m := by
  simp only [ports,expand_eq,fromPair_eq,pairsOf,List.flatMap_assoc,List.flatMap_map,
    cutPorts]

theorem ports_le (I : Instance V) (a : V) (γ d η : Rat) :
    (ports I a γ d η (times I.vertices.length)).work ≤ portCost I.vertices.length := by
  let m := times I.vertices.length
  have size : (ports I a γ d η m).out.length ≤ portsBound I.vertices.length m := by
    rw [ports_eq]
    exact ports_count ..
  exact Nat.add_le_add_right
    (expand_le (Nat.le_of_eq (pairs_size I.vertices I.vertices))
      (fun p _ => fromPair_le I a γ d η m p) size) _

theorem portCost_poly : Poly portCost := by
  have p : Poly (fun n => portsBound n (times n)) :=
    input.times (input.times (Loops.flag_poly.times Poly.square))
  exact (expand_poly Poly.square pair_poly p).plus (((constant 8).times Poly.succ).times Poly.succ)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
