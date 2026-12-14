import Orienteering.BandIntegerRoute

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
namespace Integral
open Recovery.Rounding Wood.Measure

theorem conversion_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      Calls.sumWork (rate (extraSlots/2+1)) I a b ≤ C*(I.vertices.length+1)^d :=
  Calls.total (fun _ _ => rate _) (fun _ _ => bounded _) (fee_poly _)

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + Calls.sumWork Flow.rate I a b + Restore.ordinaryWork I a b + Calls.sumWork Paths.rate I a b + Calls.sumWork (rate (extraSlots/2+1)) I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Paths.combined_bound
  obtain ⟨D,e,q⟩ := conversion_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩



end Integral
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
