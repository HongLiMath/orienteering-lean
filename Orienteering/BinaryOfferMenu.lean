import Orienteering.BinaryReturnRows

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

def ordinary (T : Tables V) (k n : Nat) (I : Instance V) (plan : Completion.Plan V)
    (a : Growth.Record V) (j : Nat) :=
  let z := Evaluation.listBlocks I a.periods a.last j
  Evaluation.charged z.work (Meter.walk (plainOffer T k n I plan a.periods a.last j) z.out)

def makeMenu (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a d : Growth.Record V) (j : Nat) (q : Fraction)
    (ms : Moves V) (es : Pairs V) :=
  let p := changeRows T k n I plan a j ms
  let z := returnRows T k n c m b I (reroute plan es) f g a d j q
  Evaluation.charged 6 (Evaluation.joinRows p z)

theorem Ready.ordinary_sim (r : Ready T I k n j w) (le : plan.n ≤ n)
    (A : V → Bool) (x : Rat) :
    Sim n w (ordinary T k n I plan (Meter.evaluate I A x).out j)
      (Evaluation.ordinaryOffers I A plan x j) := by
  unfold ordinary Evaluation.ordinaryOffers
  apply Sim.pre
  · apply sim_walk
    exact r.plain le _ _
  · exact Nat.le_trans (Nat.le_add_left ..) (unit_le ..)

/-- First change the paths with the left forest fixed. The last edge
list then becomes the initial edge list for the forest exchanges. -/
theorem PairReady.menu (r : PairReady T I k n j w c m b f g
    (Meter.evaluate I A x).out (Meter.evaluate I A y).out q η)
    (le : plan.n ≤ n) (ms : Moves V) (sz : es.length ≤ n) :
    Sim n w (makeMenu T k n c m b I plan f g (Meter.evaluate I A x).out
      (Meter.evaluate I A y).out j q ms es) (Evaluation.makeMenu I A plan x y η j m ms es) := by
  unfold makeMenu Evaluation.makeMenu
  apply Sim.pre
  · exact (r.toReady.change_rows le _ ms).join (r.return_rows (plan:=reroute plan es) le sz)
  · exact Nat.le_trans (Nat.le_add_left ..) (unit_le ..)

end Mixing

end Orienteering.Binary
