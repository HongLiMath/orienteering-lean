import Orienteering.BandFieldJobs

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
open Accuracy (times extent stepSize)
def byRadius (I : Instance V) (a b : V) (R : Rat) :=
  let B := chosen.windowBook I a b R
  let p := ports I a (Scales.outside R) (extent I R) (stepSize I R) (times I.vertices.length)
  p.work + everyJob B.tasks B.limit B.mesh B.times

def radiusCost (n : Nat) := portCost n + jointSize n*jobCost (jointSize n)

theorem radius_poly : Poly radiusCost :=
  portCost_poly.plus (joint_poly.times (composed jobCost_poly joint_poly))

theorem byRadius_le (I : Instance V) (a b : V) (R : Rat) :
    byRadius I a b R ≤ radiusCost I.vertices.length := by
  unfold byRadius
  rw [chosen.windowBook_eq]
  exact Nat.add_le_add (ports_le I a (Scales.outside R) (extent I R) (stepSize I R))
    (everyJob_le (joint_size I a b R (Scales.outside R)) _ _)

def sumWork (I : Instance V) (a b : V) :=
  Param.visits (fun z : V × V =>
    Param.visits (byRadius I z.1 z.2) (Grid.radii I)) (queries I a b)

theorem field_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      sumWork I a b ≤ C*(I.vertices.length+1)^d := by
  have p := (input.times (constant 2)).times ((input.times input).times radius_poly)
  obtain ⟨C,d,h⟩ := p
  refine ⟨C,d,?_⟩
  intro V _ I x y
  refine Nat.le_trans ?_ (h I.vertices.length)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => byRadius_le I z.1 z.2 R

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + Calls.sumWork Flow.rate I a b + Restore.ordinaryWork I a b + Calls.sumWork Paths.rate I a b + Calls.sumWork (Integral.rate (extraSlots/2+1)) I a b +
      Calls.sumWork Prices.rate I a b + (Labels.run I a b B).work + Windows.sumWork (Windows.perTrial chosen) I a b + sumWork I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Windows.combined_bound
  obtain ⟨D,e,q⟩ := field_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩
end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
