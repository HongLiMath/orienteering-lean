import Orienteering.BinaryOfferBudget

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

def offerSet (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (j : Nat)
    (xs : List V) :=
  let a := actual I b.H fs xs
  let z := evaluated (offerWalk I T k n j b xs a.out)
  (⟨z.out,a.work+z.work+4⟩ : Result _)

def offerStages (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (j : Nat) (xs ys : List V) :=
  let a := Wood.Measure.stages xs ys
  Evaluation.charged a.work (Meter.walk (fun z : List V × V => offerSet T k n I b fs j z.1) a.out)

def plainOffer (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) :=
  let a := Evaluation.pass I b fs s j xs b.H none
  let z := offerSet T k n I b fs j a.out.1
  (⟨z.out,a.work+z.work+4⟩ : Result _)

theorem Ready.offer_set (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (xs : List V) :
    Sim n w (offerSet T k n I plan gs j xs) (Evaluation.offerSet I plan gs j xs) :=
  (r.offer le xs (actual I plan.H gs xs).out).spend (actual I plan.H gs xs).work 4

theorem Ready.stages (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (xs ys : List V) :
    Sim n w (offerStages T k n I plan gs j xs ys) (Evaluation.offerStages I plan gs j xs ys) := by
  unfold offerStages Evaluation.offerStages
  apply Sim.charge
  apply sim_walk
  intro z
  exact r.offer_set le gs z.1

theorem Ready.plain (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (xs : List V) :
    Sim n w (plainOffer T k n I plan gs s j xs) (Evaluation.plainOffer I plan gs s j xs) := by
  unfold plainOffer Evaluation.plainOffer
  apply Sim.spend
  exact r.offer_set le gs _

end Mixing

end Orienteering.Binary
