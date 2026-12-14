import Orienteering.BandWindowPrices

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

def capture (J : Instance V) (A : V → Bool) (p : Rat × Rat) :=
  (p,Growth.run J A p.1,Growth.run J A p.2)

def collectPairs (J : Instance V) (A : V → Bool) :
    List (Rat × Rat) → Growth.Meter.Result (List ((Rat × Rat) × Record V × Record V))
  | [] => ⟨[],1⟩
  | p::ps =>
    let left := Growth.Meter.evaluate J A p.1
    let right := Growth.Meter.evaluate J A p.2
    let rest := collectPairs J A ps
    ⟨(p,left.out,right.out)::rest.out,left.work+right.work+12+rest.work⟩

theorem pairs_eq (J : Instance V) (A : V → Bool) (ps : List (Rat × Rat)) :
    (collectPairs J A ps).out = ps.map (capture J A) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [collectPairs,ih,List.map_cons,capture,Meter.evaluate_eq]

def pairCost (n : Nat) := Meter.limit n + Meter.limit n + 12

theorem pairs_le (J : Instance V) (A : V → Bool) (ps : List (Rat × Rat))
    (ok : ∀ p ∈ ps, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    (collectPairs J A ps).work ≤ ps.length*pairCost J.vertices.length + 1 := by
  induction ps with
  | nil => simp [collectPairs]
  | cons p ps ih =>
    obtain ⟨l,r⟩ := ok p (.head _)
    specialize ih (fun q m => ok q (.tail _ m))
    have hl := Meter.evaluate_bound J A l
    have hr := Meter.evaluate_bound J A r
    simp only [collectPairs,List.length_cons,Nat.succ_mul]
    unfold pairCost at ih ⊢
    omega

theorem pairCost_poly : Poly pairCost :=
  (Meter.limit_poly.plus Meter.limit_poly).plus (constant 12)

end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
