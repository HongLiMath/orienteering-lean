import Orienteering.BandFieldExpand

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

open Program

def gridFronts (I : Instance V) (a : V) (γ : Rat) (f : V → Bool) :
    Meter.Result (List (Loops.Port V)) :=
  let n := I.vertices.length
  let ps := I.vertices.flatMap fun i => I.vertices.map fun j =>
    Port.mk j (Cuts.front I a γ f i j)
  ⟨ps,n*(n*(n*(16*n+32)+12)+6)+1⟩

def frontCost (n : Nat) := n*(n*(n*(16*n+32)+12)+6)+1

theorem front_poly : Poly frontCost :=
  (input.times ((input.times ((input.times (((constant 16).times input).plus
    (constant 32))).plus (constant 12))).plus (constant 6))).plus (constant 1)

def fromPair (I : Instance V) (a : V) (γ d η : Rat) (m : Nat) (p : V × V) :
    Meter.Result (List (Loops.Port V)) :=
  let flags := catalog (Loops.core I a p.1 p.2 γ d) (Loops.terminals p.1 p.2)
    (coreJobs I a p.1 p.2 γ d) d η m
  let ports := expandRows (gridFronts I a γ) flags.out
  let n := I.vertices.length
  ⟨ports.out,flags.work+ports.work+64*(n+1)*(n+1)⟩

def pairCost (n m : Nat) :=
  let c := flagBound n m
  catalogCost n m (tableSize n m) + expandCost c (frontCost n) (c*(n*n))+64*(n+1)*(n+1)

theorem fromPair_eq (I : Instance V) (a : V) (γ d η : Rat) (m : Nat) (p : V × V) :
    (fromPair I a γ d η m p).out =
      (flagsFor I a p.1 p.2 γ d η m).flatMap fun f =>
        I.vertices.flatMap fun i => I.vertices.map fun j => Port.mk j (Cuts.front I a γ f i j) := by
  simp only [fromPair,catalog_eq,expand_eq,gridFronts,flagsFor]

theorem fromPair_le (I : Instance V) (a : V) (γ d η : Rat) (m : Nat) (p : V × V) :
    (fromPair I a γ d η m p).work ≤ pairCost I.vertices.length m := by
  have sz := flags_count I a p.1 p.2 γ d η m
  have c := catalog_le (Loops.core I a p.1 p.2 γ d) (Loops.terminals p.1 p.2)
    (core_size I a p.1 p.2 γ d m) d η
  simp only [fromPair,catalog_eq,pairCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add c
  refine expand_le sz (fun _ _ => Nat.le_refl _) ?_
  rw [expand_eq]
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ sz)
  intro f _
  apply flat_size
  intro i _
  simp

open Accuracy (times)

theorem pair_poly : Poly fun n => pairCost n (times n) := by
  have y := catalog_poly Accuracy.times_poly Loops.table_poly
  have f := expand_poly flag_poly front_poly (flag_poly.times Poly.square)
  exact (y.plus f).plus (((constant 64).times Poly.succ).times Poly.succ)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
