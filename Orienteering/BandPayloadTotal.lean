import Orienteering.PackedRun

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
namespace Labels

def run (I : Instance V) (a b : V) (B : Rat) :=
  DP.Packed.runFamily I (Program.family I (engine I) (Grid.size I)) a b B

theorem output (I : Instance V) (a b : V) (B : Rat) :
    (run I a b B).out = search I a b B :=
  (DP.Packed.runFamily_eq I (engine I) a b B).1

theorem performance (h : Common.ContactCoverage I) (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (a b : V) (B : Rat) (hB : I.d a b ≤ B) :
    length I a b (run I a b B).out ≤ B ∧
    optimum I a b B ≤ 2 * reward I a b (run I a b B).out := by
  rw [output]
  exact Common.contact_performance h metric a b B hB

theorem run_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      (run I a b B).work ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := (DP.Packed.total_poly chosen.combinedSize_poly).plus
    (DP.Packed.opening_poly (Payload.input_poly chosen))
  refine ⟨C,d,fun _ _ I a b B => ?_⟩
  rw [run,(DP.Packed.runFamily_eq ..).2]
  exact Nat.le_trans (Nat.add_le_add
    (DP.Packed.total_le I (engine I) a b B (chosen.combinedSize_le I))
    (DP.Packed.readWork_le I (engine I) a b (Payload.input_bound chosen I))) (h _)

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + Calls.sumWork Flow.rate I a b + Restore.ordinaryWork I a b + Calls.sumWork Paths.rate I a b + Calls.sumWork (Integral.rate (extraSlots/2+1)) I a b +
      Calls.sumWork Prices.rate I a b + (run I a b B).work ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Prices.combined_bound
  obtain ⟨D,e,q⟩ := run_bound
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b B)) (up I.vertices.length)⟩
end Labels
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
