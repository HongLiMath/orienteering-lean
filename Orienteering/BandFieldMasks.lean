import Orienteering.BandFieldTable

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

theorem samples_nn {u : Rat} (h : u ∈ Cuts.samples (Param.grid jobs d η m)) : 0 ≤ u := by
  rcases List.mem_append.mp h with mem|mem
  · exact grid_nonneg u mem
  obtain ⟨⟨l,r⟩,pair,eq⟩ := List.mem_map.mp mem
  obtain ⟨a,b⟩ := ends (neighbor_pair.mp pair)
  have lh := grid_nonneg l a
  have rh := grid_nonneg r b
  change (l+r)/2 = u at eq
  have e : (l+r)/2*2 = l+r := Rat.div_mul_cancel (by decide)
  grind

/-- A probe need not advance the numeric fields for the rest of its
last period. At that point the component labels have their final values. -/
def masks (I : Instance V) (A : V → Bool) (l t : Rat) : Meter.Result (List (V → Bool)) :=
  let h := runTo I A t (3*I.vertices.length) l
  let n := I.vertices.length
  ⟨I.vertices.map (Cuts.mask h.out.state),h.work+n*(n*(8*n+16)+8)+6⟩

def maskCost (n : Nat) := runCost n+n*(n*(8*n+16)+8)+6

theorem masks_eq (I : Instance V) (A : V → Bool) (l t : Rat) :
    (masks I A l t).out = I.vertices.map (Cuts.mask (sample I A l t)) := by
  simp only [masks,runTo_eq,sample]
  have e := readout I ⟨start I A l,t⟩ (3*I.vertices.length)
  dsimp only at e
  rw [e]
  rfl

theorem masks_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (t : Rat) :
    (masks I A l t).work ≤ maskCost I.vertices.length :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (runTo_le A t pos (Nat.le_refl (3*I.vertices.length))) _) _

theorem maskCost_poly : Poly maskCost :=
  (runCost_poly.plus (input.times
    ((input.times (((constant 8).times input).plus (constant 16))).plus (constant 8)))).plus (constant 6)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
