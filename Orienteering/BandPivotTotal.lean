import Orienteering.BandPivotBatch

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
namespace Calls
open Program
def sumWork (fee : Charge V) (I : Instance V) (a b : V) :=
  Param.visits (fun z : V × V =>
    Param.visits (byRadius fee I z.1 z.2 (extraSlots/2+1)) (Grid.radii I)) (queries I a b)

theorem total {capF : Nat → Nat} (fee : ∀ V : Type, [DecidableEq V] → Charge V)
    (costs : ∀ (V : Type) [DecidableEq V], Bounded (fee V) (extraSlots/2+1) capF)
    (pc : Poly capF) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      sumWork (fee V) I a b ≤ C*(I.vertices.length+1)^d := by
  have p := (input.times (constant 2)).times
    ((input.times input).times (radius_poly pc (extraSlots/2+1)))
  obtain ⟨C,d,h⟩ := p
  refine ⟨C,d,?_⟩
  intro V _ I x y
  refine Nat.le_trans ?_ (h I.vertices.length)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => byRadius_bound (costs V) I z.1 z.2 R

theorem fractional_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      sumWork Flow.rate I a b ≤ C*(I.vertices.length+1)^d :=
  total (fun _ _ => Flow.rate) (fun _ _ => fractional_bounded _) (Flow.cost_poly _)

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + sumWork Flow.rate I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Metered.combined_bound
  obtain ⟨D,e,q⟩ := fractional_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩
end Calls
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
