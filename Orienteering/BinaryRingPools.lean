import Orienteering.BinaryCloseRings

namespace Orienteering.Binary

namespace Reserves
open Bits Growth Growth.Param
open Discount (Trip)
open Growth.Completion.Restricted.Series.Loops (Scheme)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Forest (Journal DescribesRun)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η : Rat} {p q : Fraction}
    {f : Journal V} {a : Growth.Record V} {A base : V → Bool}
    {cfg : Scheme V} {plan : Completion.Plan V}
    {es : List (V × V)} {xs : List V} {tree : Wood V} {s : Discount.Block V}
    {θ : Rat × Rat}
open Discount.Reserve Discount.Recovery
open Flow (Charge)
variable {r : Charge V} {rs : List (Charge V)} {ss : List (Discount.Block V)}
open Growth.Completion.Restricted.Series.Loops (catalog_size)
variable {z : Movement.Bundle V} {f' : Journal V} {D₁ D₂ : Nat}

def pool (T : Tables V) (k b c j K : Nat) (I : Instance V) (f : Journal V)
    (q : Fraction) (base : V → Bool) :=
  let r := closeRings T k b c j K I f q base
  (⟨[]::r.out,r.work+2⟩ : Eval _)

def bank (T : Tables V) (k b c j D : Nat) (I : Instance V) (f f' : Journal V)
    (q : Fraction) (base : V → Bool) :=
  let a := closeRings T k b c j D I f q base
  let u := closeRings T k b c j D I f' q base
  (⟨a.out++u.out,a.work+u.work+4*(a.out.length+1)⟩ : Eval _)

def bankCost (N k b c j D : Nat) :=
  closeCost N k b c j D+closeCost N k b c j D+4*((choices N)^D+1)

theorem pool_spec (u : Data k T I B) (d : DescribesRun I c f (Meter.evaluate I A x).out)
    (pos : 0 ≤ x) (v : Holds b q cfg.g) (j : Nat) :
    let y := pool T k b c j cfg.small I f q cfg.base
    y.out = (Evaluation.loadPool I A cfg x j).out ∧
      y.work ≤ closeCost I.vertices.length k b c j cfg.small + 2 := by
  obtain ⟨e,t⟩ := close_spec u d pos v cfg.base j cfg.small
  exact ⟨congrArg (List.cons []) e,Nat.add_le_add_right t _⟩

theorem bank_spec (u : Data k T I B) (d : DescribesRun I c f (Meter.evaluate I A x).out)
    (e : DescribesRun I c f' (Meter.evaluate I A y).out)
    (lo : 0 ≤ x) (hi : 0 ≤ y) (v : Holds b q cfg.g) (j : Nat) :
    let z := bank T k b c j cfg.large I f f' q cfg.base
    z.out = (Evaluation.loadBank I A cfg x y j).out ∧
      z.work ≤ bankCost I.vertices.length k b c j cfg.large := by
  obtain ⟨a,t⟩ := close_spec u d lo v cfg.base j cfg.large
  obtain ⟨r,w⟩ := close_spec u e hi v cfg.base j cfg.large
  simp only [bank,Evaluation.loadBank,a,r,Evaluation.close_eq]
  have m := catalog_size I A lo cfg.g cfg.base cfg.large
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add t w) (Nat.mul_le_mul_left 4 (Nat.succ_le_succ m))⟩

end Reserves

end Orienteering.Binary
