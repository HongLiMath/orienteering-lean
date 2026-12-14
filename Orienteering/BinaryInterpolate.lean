import Orienteering.BinaryMenuRoom

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}
variable {tree nextTree : Wood V} {rules levels : List (V → Bool)}
    {xs ys : List V} {x₀ y₀ : V}
variable {edge t₀ : V × V} {allowed : V × V → Bool}
open Growth.Meter (Result)
open Evaluation (PlanSize)
variable {state : Growth.State V} {extra : Nat} {ms : Moves V}
open DP Growth.Param Growth.Param.Wood.Measure
open Growth.Completion.Virtual Discount.Recovery
open Prune (Pairs)
open Evaluation (Motion)
open Discount (Trip)
open Growth.Completion.Restricted.Series.Loops (Scheme)
variable {y : Rat} {cfg : Scheme V} {U : Motion V}
    {ls hs bs : List (List (Trip V))}

def interpolate (T : Tables V) (k h t j m K D b l : Nat) (ok : ∃ I B, Data k T I B)
    (plan : Completion.Plan V) (q : Fraction) (z : Movement.Bundle V)
    (ls hs bs : List (List (Trip V))) :=
  let n := menuRoom T.vertices.length h t j m K D
  let c := Forest.capacity k 0 l (3*k)
  runMenus T k n c m b ok plan z.records.1 z.records.2 j q z.motion ls hs bs

def interpolateCost (N k h t j m K D b l : Nat) :=
  let n := menuRoom N h t j m K D
  menusCost k n (Forest.capacity k 0 l (3*k)) m b j

theorem interpolate_spec {z : Movement.Bundle V}
    (u : Data k T I B) (ok : ∃ I B, Data k T I B)
    (pr : Forest.MatchesBoth I A k l z.records θ)
    (lo : 0 ≤ θ.1) (hi : 0 ≤ θ.2) (v : Holds b q η)
    (pl : PlanSize plan h) (mo : Evaluation.SmallMotion z.motion t)
    (cfg : Scheme V) (j m : Nat) :
    let y := interpolate T k h t j m cfg.small cfg.large b l ok plan q z
      (Evaluation.loadPool I A cfg θ.1 j).out (Evaluation.loadPool I A cfg θ.2 j).out
      (Evaluation.loadBank I A cfg θ.1 θ.2 j).out
    y.out = (Evaluation.useMotion I A plan cfg θ.1 θ.2 η j m z.motion).out ∧
      y.work ≤ interpolateCost I.vertices.length k h t j m cfg.small cfg.large b l := by
  obtain ⟨s,e,d,w⟩ := menu_bounds pl mo lo hi I A cfg η m j
  have r := ready_of_both (f:=z.records.1) (g:=z.records.2) u pr lo hi v s j m
  simp only [interpolate,interpolateCost,u.vertices]
  exact run_menus u ok r e d w

end Mixing

end Orienteering.Binary
