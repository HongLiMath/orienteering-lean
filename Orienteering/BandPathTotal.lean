import Orienteering.BandPathArcs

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
namespace Paths
open Recovery.Pairing

def rate (J : Instance V) (x : V) (A : V → Bool) (Z : Zone V)
    (ds : Pairs V) (h : Nat) (l : Rat) := (paths J x Z ds h (Growth.run J A l)).work

def price (k n : Nat) := Recovery.Pairing.cost (rawCost k (ticks n+1) n) (2*k+1)

theorem rate_bound (k : Nat) : Calls.Bounded (rate (V:=V)) k (price k) := by
  intro J x A Z ds l pin lp len _
  exact pair_le len (rounded_le J Z pin lp (Nat.succ_pos _) len)

theorem price_poly (k : Nat) : Poly (price k) := by
  have d := constant (2*k+1)
  have e := d.times Poly.succ
  have w := e.plus (constant 2)
  have t := ticks_poly.plus (constant 1)
  have i := (t.times (t.times (w.times w))).times e
  have b := (((constant 3).times input).times input).times input
  exact Recovery.Pairing.cost_poly (i.plus b) d

theorem pairing_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      Calls.sumWork rate I a b ≤ C*(I.vertices.length+1)^d :=
  Calls.total (fun _ _ => rate) (fun _ _ => rate_bound _) (price_poly _)

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b + Calls.sumWork Flow.rate I a b + Restore.ordinaryWork I a b + Calls.sumWork rate I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Restore.combined_bound
  obtain ⟨D,e,q⟩ := pairing_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩


end Paths
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
