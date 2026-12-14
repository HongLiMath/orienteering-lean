import Orienteering.BandWindowSum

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
namespace Windows
open Scales Growth.Completion.Restricted.Series.Landmarks
variable {q E slots extra : Nat}

def perTrial (sc : Scales (extra+3) (variationFactor q) E) : Cost V sc :=
  fun I a R e => (prepare sc I a R e).work

theorem perTrial_le (sc : Scales (extra+3) (variationFactor q) E) :
    Bounded sc (perTrial (V:=V) sc) (prepareCost sc) := prepare_le sc

theorem records_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      sumWork (perTrial chosen) I a b ≤ C*(I.vertices.length+1)^d :=
  total chosen (fun _ _ => perTrial chosen) (fun _ _ => perTrial_le chosen) (prepareCost_poly _)
theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + Calls.sumWork Flow.rate I a b + Restore.ordinaryWork I a b + Calls.sumWork Paths.rate I a b + Calls.sumWork (Integral.rate (extraSlots/2+1)) I a b +
      Calls.sumWork Prices.rate I a b + (Labels.run I a b B).work + sumWork (perTrial chosen) I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Labels.combined_bound
  obtain ⟨D,e,q⟩ := records_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩
end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
