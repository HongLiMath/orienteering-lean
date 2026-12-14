import Orienteering.BinaryStageEntries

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

def entriesAt (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (j : Nat) (xs ys : List V) :=
  Evaluation.charged (4*(I.vertices.length+1)) (offerStages T k n I b fs j xs (ys.take I.vertices.length))

def goToward (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) :=
  let a := Evaluation.pass I b fs s j xs b.H none
  Evaluation.charged a.work (entriesAt T k n I b fs j xs a.out.2)

def goPhases (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (v : V) :=
  let a := Evaluation.pass I b fs s j xs b.H (some v)
  Evaluation.charged a.work (Evaluation.joinRows (entriesAt T k n I b fs j xs a.out.2) (goToward T k n I b fs s j a.out.1))

def goChange (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (es : Pairs V) (xs : List V) :=
  let a := Evaluation.pass I b fs s j xs es none
  let z := goToward T k n I b fs s j a.out.1
  let w := Evaluation.collect (goPhases T k n I (reroute b es) fs s j a.out.1) I.vertices
  Evaluation.charged a.work (Evaluation.joinRows z w)

def offersFor (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (es : Pairs V) :=
  Evaluation.allBlocks I fs s j (goChange T k n I b fs s j es)

theorem Ready.entries (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (xs ys : List V) :
    Sim n w (entriesAt T k n I plan gs j xs ys) (Evaluation.entriesAt I plan gs j xs ys) :=
  (r.stages le gs xs (ys.take I.vertices.length)).charge _

theorem Ready.toward (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (xs : List V) :
    Sim n w (goToward T k n I plan gs s j xs) (Evaluation.goToward I plan gs s j xs) := by
  unfold goToward Evaluation.goToward
  apply Sim.charge
  exact r.entries le gs xs _

theorem Ready.phases (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (xs : List V) (v : V) :
    Sim n w (goPhases T k n I plan gs s j xs v) (Evaluation.goPhases I plan gs s j xs v) := by
  unfold goPhases Evaluation.goPhases
  apply Sim.charge
  exact (r.entries le gs xs _).join (r.toward le gs s _)

theorem Ready.change (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (es : Pairs V) (xs : List V) :
    Sim n w (goChange T k n I plan gs s j es xs) (Evaluation.goChange I plan gs s j es xs) := by
  unfold goChange Evaluation.goChange
  apply Sim.charge
  apply Sim.join
  · exact r.toward le gs s _
  · apply sim_collect
    exact r.phases (plan:=reroute plan es) le gs s _

theorem Ready.offers_for (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (es : Pairs V) :
    Sim n w (offersFor T k n I plan gs s j es) (Evaluation.offersFor I plan gs s j es) :=
  sim_blocks I gs s j (r.change le gs s es)

end Mixing

end Orienteering.Binary
