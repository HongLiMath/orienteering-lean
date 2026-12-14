import Orienteering.BandFieldMasks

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

def byTime (I : Instance V) (A : V → Bool) (η : Rat) (m : Nat) (u : Rat) :
    Meter.Result (List (V → Bool)) :=
  let w := Meter.walk (masks I A u) (moments η m)
  ⟨w.out.flatten,w.work+(m+1)*(3*I.vertices.length+14)+3⟩

def timeCost (n m : Nat) := (m+1)*(maskCost n+2)+1+(m+1)*(3*n+14)+3

theorem byTime_le (I : Instance V) (A : V → Bool) (η : Rat) (m : Nat) (pos : 0 ≤ l) :
    (byTime I A η m l).work ≤ timeCost I.vertices.length m := by
  have p := Meter.walk_work (masks I A l) (moments η m) (fun t _ => masks_le I A pos t)
  have eq : (moments η m).length = m+1 := by simp [moments]
  rw [eq] at p
  exact Nat.add_le_add_right (Nat.add_le_add_right p _) _

def catalog (I : Instance V) (A : V → Bool) (jobs : List Job) (d η : Rat) (m : Nat) :
    Meter.Result (List (V → Bool)) :=
  let grid := table jobs d η m
  let w := Meter.walk (byTime I A η m) (Cuts.samples grid.out)
  ⟨w.out.flatten,grid.work+w.work+grid.out.length*(8*((m+1)*I.vertices.length)+24)+6⟩

theorem catalog_eq (I : Instance V) (A : V → Bool) (jobs : List Job) (d η : Rat) (m : Nat) :
    (catalog I A jobs d η m).out = Cuts.catalog I A jobs d η m := by
  simp only [catalog,Cuts.catalog,table_eq,Meter.walk_out,byTime,masks_eq,List.flatMap_def]

def catalogCost (n m big : Nat) :=
  amount big+(2*gridCount big*(timeCost n m+2)+1)+gridCount big*(8*((m+1)*n)+24)+6

theorem catalog_le (I : Instance V) (A : V → Bool) (size : Size jobs m n) (d η : Rat) :
    (catalog I A jobs d η m).work ≤ catalogCost I.vertices.length m n := by
  have a := table_le size d η
  have len := grid_count size d η
  have two := Nat.le_trans (Cuts.samples_le _) (Nat.mul_le_mul_left 2 len)
  have work := Meter.walk_work (byTime I A η m) (Cuts.samples (Param.grid jobs d η m))
    (fun l mem => byTime_le I A η m (samples_nn mem))
  simp only [catalog,table_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a (Nat.le_trans work
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ two) _))) (Nat.mul_le_mul_right _ len)) _

theorem catalog_poly {j big : Nat → Nat} (p : Poly j) (q : Poly big) :
    Poly fun n => catalogCost n (j n) (big n) := by
  have m := p.plus (constant 1)
  have t := (((m.times (maskCost_poly.plus (constant 2))).plus (constant 1)).plus
    (m.times (((constant 3).times input).plus (constant 14)))).plus (constant 3)
  have g := composed grid_poly q
  exact (((composed amount_poly q).plus ((((constant 2).times g).times
    (t.plus (constant 2))).plus (constant 1))).plus
    (g.times (((constant 8).times (m.times input)).plus (constant 24)))).plus (constant 6)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
