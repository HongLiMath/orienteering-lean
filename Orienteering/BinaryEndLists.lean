import Orienteering.BinaryOfferMenu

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

def oneEnd (T : Tables V) (k n : Nat) (I : Instance V) (plan : Completion.Plan V)
    (a : Growth.Record V) (j : Nat) (es : Pairs V) (ts : List (Trip V)) :=
  let z := ordinary T k n I (reroute plan (es++Discount.arcs ts)) a j
  Evaluation.charged (12*(es.length+Evaluation.weight ts+1)) z

def endList (T : Tables V) (k n : Nat) (I : Instance V) (plan : Completion.Plan V)
    (a : Growth.Record V) (j : Nat) (es : Pairs V) (ls : List (List (Trip V))) :=
  Evaluation.collect (oneEnd T k n I plan a j es) ls

def addReserve (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a d : Growth.Record V) (j : Nat) (q : Fraction)
    (v : Motion V) (rs : List (Trip V)) :=
  let u := Evaluation.augSteps rs v.steps
  Evaluation.charged u.work (makeMenu T k n c m b I plan f g a d j q u.out v.last)

theorem Ready.ends (r : Ready T I k n j w) (le : plan.n ≤ n)
    (A : V → Bool) (x : Rat) (es : Pairs V) (ls : List (List (Trip V))) :
    Sim n w (endList T k n I plan (Meter.evaluate I A x).out j es ls)
      (Evaluation.endList I A plan x j es ls) := by
  unfold endList Evaluation.endList
  apply sim_collect
  intro ts
  unfold oneEnd Evaluation.oneEnd
  apply Sim.charge
  exact r.ordinary_sim (plan:=reroute plan (es++Discount.arcs ts)) le A x

theorem PairReady.reserve (r : PairReady T I k n j w c m b f g
    (Meter.evaluate I A x).out (Meter.evaluate I A y).out q η)
    (le : plan.n ≤ n) (sz : U.last.length ≤ n) (rs : List (Trip V)) :
    Sim n w (addReserve T k n c m b I plan f g (Meter.evaluate I A x).out
      (Meter.evaluate I A y).out j q U rs) (Evaluation.addReserve I A plan x y η j m U rs) := by
  unfold addReserve Evaluation.addReserve
  apply Sim.charge
  exact r.menu le _ sz

end Mixing

end Orienteering.Binary
