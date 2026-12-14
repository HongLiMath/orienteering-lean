import Orienteering.BandPriceTable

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
namespace Prices
/-- A table is generated before the row loop. Charging its full cost
at each entry is an upper bound because the list starts with zero. -/
def rate : Calls.Charge V := fun J x A _ _ h _ => (table J A x (h-1)).work

theorem covers (J : Instance V) (A : V → Bool) (x : V) (Z : Zone V) (ds : Pairs V)
    (m : Nat) (both : Bool) (test : ds.all Z.inside = true) :
    (table J A x m).work ≤ Calls.seriesWork rate both J x A Z ds m := by
  rw [Calls.seriesWork,if_pos test]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [rates,Param.grid,Param.ordered,Param.visits]
  exact Nat.le_add_right _ _

theorem per_table (J : Instance V) (x : V) (A : V → Bool) (Z : Zone V)
    (ds : Pairs V) (l : Rat) (j : Nat) :
    rate J x A Z ds (j+1) l ≤ amount J.vertices.length (j+1) := by
  unfold rate
  rw [Nat.add_sub_cancel]
  exact table_le J A x j

theorem bounded (k : Nat) : Calls.Bounded (rate (V:=V)) k
    (fun n => amount n (ticks n+1)) := by
  intro J x A Z ds l _ _ _ _
  exact per_table J x A Z ds l (ticks J.vertices.length)

theorem generation_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      Calls.sumWork rate I a b ≤ C*(I.vertices.length+1)^d :=
  Calls.total (fun _ _ => rate) (fun _ _ => bounded _)
    (amount_poly (ticks_poly.plus (constant 1)))

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + Calls.sumWork Flow.rate I a b + Restore.ordinaryWork I a b + Calls.sumWork Paths.rate I a b + Calls.sumWork (Integral.rate (extraSlots/2+1)) I a b +
      Calls.sumWork rate I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Integral.combined_bound
  obtain ⟨D,e,q⟩ := generation_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩
end Prices
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
