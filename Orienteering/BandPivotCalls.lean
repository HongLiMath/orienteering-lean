import Orienteering.BandPivotFlow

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

abbrev Charge (V : Type) :=
  Instance V → V → (V → Bool) → Zone V → Pairs V → Nat → Rat → Nat

def Bounded (f : Charge V) (k : Nat) (b : Nat → Nat) :=
  ∀ (J : Instance V) (x : V) (A : V → Bool) (Z : Zone V) (ds : Pairs V) (l : Rat),
    A x → 0 ≤ l → ds.length ≤ 2*k+1 → Z.Legal ds →
    f J x A Z ds (ticks J.vertices.length+1) l ≤ b J.vertices.length

variable {f : Charge V} {capF : Nat → Nat}

def seriesWork (f : Charge V) (both : Bool) (J : Instance V) (x : V)
    (A : V → Bool) (Z : Zone V) (ds : Pairs V) (m : Nat) :=
  if ds.all Z.inside then
    let rs := rates J A x m
    let pay := f J x A Z ds (m+1)
    Param.visits pay rs + if both then
      Param.visits (fun p : Rat × Rat => pay p.1 + pay p.2) (neighbors rs)
    else 0
  else 0

def rateBound (b : Nat → Nat) (n : Nat) :=
  let s := Precision.limitCount n (ticks n+1)
  s*b n + s*(b n+b n)

theorem series_le (costs : Bounded f k capF) (both : Bool)
    (J : Instance V) (Z : Zone V) (pin : A x) (len : ds.length ≤ 2*k+1) :
    seriesWork f both J x A Z ds (ticks J.vertices.length) ≤ rateBound capF J.vertices.length := by
  let m := ticks J.vertices.length
  have count : (rates J A x m).length ≤ Precision.limitCount J.vertices.length (m+1) := by
    apply Precision.limit_count
  rw [seriesWork]
  split
  next test =>
    have priced (p) (mem : p ∈ rates J A x m) :=
      costs J x A Z ds p pin (nonneg_rates J A x mem) len (List.all_eq_true.mp test)
    refine Nat.add_le_add (Nat.le_trans (Param.visits_bound priced)
      (Nat.mul_le_mul_right _ count)) ?_
    split
    · refine Nat.le_trans (Param.visits_bound ?_)
        (Nat.mul_le_mul_right _ (Nat.le_trans (neighbor_length _) count))
      rintro ⟨l,r⟩ mem
      obtain ⟨a,b⟩ := ends (neighbor_pair.mp mem)
      exact Nat.add_le_add (priced l a) (priced r b)
    exact Nat.zero_le _
  exact Nat.zero_le _

theorem rate_poly (h : Poly capF) : Poly (rateBound capF) := by
  have s := Precision.limit_poly (ticks_poly.plus (constant 1))
  exact (s.times h).plus (s.times (h.plus h))

theorem fractional_bounded (k : Nat) :
    Bounded (V:=V) Flow.rate k (Flow.cost k) :=
  fun J _ _ Z _ _ pin lp len _ => Flow.rate_le J Z pin lp len

end Calls
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
