import Orienteering.BinaryRingPools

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

def candidates (T : Tables V) (k h t j m K D b l : Nat) (ok : ∃ I B, Data k T I B)
    (plan : Completion.Plan V) (q p : Fraction) (base : V → Bool) (z : Movement.Bundle V) :=
  let c := Forest.capacity k 0 l (3*k)
  let I := Mixing.instanceOf T k ok
  let a := pool T k k c j K I z.records.1 p base
  let d := pool T k k c j K I z.records.2 p base
  let r := bank T k k c j D I z.records.1 z.records.2 p base
  let v := Mixing.interpolate T k h t j m K D b l ok plan q z a.out d.out r.out
  (⟨v.out,a.work+d.work+r.work+v.work+12⟩ : Eval _)

def candidatesCost (N k h t j m K D b l : Nat) :=
  let c := Forest.capacity k 0 l (3*k)
  let a := closeCost N k k c j K+2
  a+a+bankCost N k k c j D+Mixing.interpolateCost N k h t j m K D b l+12

theorem candidates_spec (u : Data k T I B) (ok : ∃ I B, Data k T I B)
    (pr : Forest.MatchesBoth I A k l z.records θ)
    (lo : 0 ≤ θ.1) (hi : 0 ≤ θ.2) (v : Holds b q η) (s : Holds k p cfg.g)
    (pl : Evaluation.PlanSize plan h) (mo : Evaluation.SmallMotion z.motion t) (j m : Nat) :
    let y := candidates T k h t j m cfg.small cfg.large b l ok plan q p cfg.base z
    y.out = (Evaluation.useMotion I A plan cfg θ.1 θ.2 η j m z.motion).out ∧
      y.work ≤ candidatesCost I.vertices.length k h t j m cfg.small cfg.large b l := by
  obtain ⟨a,w⟩ := pool_spec u pr.1 lo s j
  obtain ⟨d,r⟩ := pool_spec u pr.2 hi s j
  obtain ⟨e,f⟩ := bank_spec u pr.1 pr.2 lo hi s j
  obtain ⟨z,y⟩ := Mixing.interpolate_spec (z:=z) u ok pr lo hi v pl mo cfg j m
  simp only [candidates,Mixing.instance_eq u ok,a,d,e]
  exact ⟨z,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w r) f) y) _⟩

end Reserves

end Orienteering.Binary
