import Orienteering.BinaryExchangeTest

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

def swapEdges (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (r : Growth.Record V)
    (flags : List (V → Bool)) (j : Nat) (xs : List V) (target f : Wood V) :
    Pairs V → Result (List (DP.Arc V))
  | [] => ⟨[],1⟩
  | (x,y)::es =>
    let u := Evaluation.insertLink I f target x y
    let a := Evaluation.charged u.work (mixedStep T k n I b f u.out r flags j xs x y)
    Evaluation.joinRows a (swapEdges T k n I b r flags j xs target u.out es)

theorem Ready.swap (r : Ready T I k n j w) (le : plan.n ≤ n)
    (cost : comparisonCost k n ≤ w) (a : Growth.Record V) (rules : List (V → Bool))
    (xs : List V) (target f : Wood V) (es : Pairs V) :
    Sim n w (swapEdges T k n I plan a rules j xs target f es)
      (Evaluation.swapEdges I plan a rules j xs target f es) := by
  induction es generalizing f with
  | nil => exact Sim.same n w ⟨[],1⟩
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [swapEdges,Evaluation.swapEdges]
    apply Sim.join
    · apply Sim.charge
      exact r.step le cost f _ a rules xs x y
    · exact ih _

structure PairReady (T : Tables V) (I : Instance V) (k n j w c m b : Nat)
    (f g : Journal V) (a d : Growth.Record V) (q : Fraction) (η : Rat)
    : Prop extends Ready T I k n j w where
  comparison : comparisonCost k n ≤ w
  price : snapshotCost k c m b n n ≤ w
  first : DescribesRun I c f a
  last : DescribesRun I c g d
  start : a.periods.length ≤ n
  stop : d.periods.length ≤ n
  tick : Holds b q η

end Mixing

end Orienteering.Binary
