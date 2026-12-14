import Orienteering.BinaryReleaseRows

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

def mixedOffer (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (j : Nat) (xs : List V) :=
  let p := Wood.Measure.build I ⟨[],[]⟩ b.H
  let q := selectAll (Discount.Recovery.accept p.out xs) f.links
  let z := evaluated (offerWalk I T k n j b xs q.out)
  (⟨z.out,p.work+q.work+z.work+5⟩ : Result _)

def mixedRows (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (j : Nat) (xs ys : List V) :=
  let a := Wood.Measure.stages xs ys
  Evaluation.charged a.work (Meter.walk (fun z : List V × V => mixedOffer T k n I b f j z.1) a.out)

def exchanged (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (levels flags : List (V → Bool)) (j : Nat) (xs : List V) (x y : V) :=
  let a := Evaluation.treePass I (Wood.augment f x y) levels flags j xs
  let c := Evaluation.rotationChoice I f levels flags j a.out.1 x y
  let u := mixedRows T k n I b c.out.1 j a.out.1 c.out.2
  Evaluation.charged (a.work+c.work+5) (Evaluation.firstRows I.vertices.length u)

theorem Ready.mixed_offer (r : Ready T I k n j w) (le : plan.n ≤ n)
    (f : Wood V) (xs : List V) :
    Sim n w (mixedOffer T k n I plan f j xs) (Evaluation.mixedOffer I plan f j xs) := by
  unfold mixedOffer Evaluation.mixedOffer
  apply Sim.spend
  exact r.offer le xs _

theorem Ready.mixed_rows (r : Ready T I k n j w) (le : plan.n ≤ n)
    (f : Wood V) (xs ys : List V) :
    Sim n w (mixedRows T k n I plan f j xs ys) (Evaluation.mixedRows I plan f j xs ys) := by
  unfold mixedRows Evaluation.mixedRows
  apply Sim.charge
  apply sim_walk
  exact fun z => r.mixed_offer le f z.1

theorem Ready.exchanged_sim (r : Ready T I k n j w) (le : plan.n ≤ n)
    (f : Wood V) (levels rules : List (V → Bool)) (xs : List V) (x y : V) :
    Sim n w (exchanged T k n I plan f levels rules j xs x y)
      (Evaluation.exchanged I plan f levels rules j xs x y) := by
  unfold exchanged Evaluation.exchanged
  apply Sim.charge
  apply Sim.first
  exact r.mixed_rows le _ _ _

end Mixing

end Orienteering.Binary
