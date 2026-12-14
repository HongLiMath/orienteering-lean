import Orienteering.BinaryEndLists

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

def allExtensions (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a d : Growth.Record V) (j : Nat) (q : Fraction)
    (v : Motion V) (ls hs bs : List (List (Trip V))) :=
  Evaluation.collect (fun ts => Evaluation.collect (fun us =>
    let e := Evaluation.interleave v ts us
    Evaluation.charged e.work
      (Evaluation.collect (addReserve T k n c m b I plan f g a d j q e.out) bs)) hs) ls

theorem sim_charge_if {X : Type} {a b : Result (List X)} (i : Nat)
    (p : i ≤ n → Sim n w a b) :
    Sim n w (Evaluation.charged i a) (Evaluation.charged i b) := by
  intro l
  have z : i ≤ n := by simp only [Evaluation.charged] at l; omega
  exact (p z).charge i l

theorem PairReady.extensions (r : PairReady T I k n j w c m b f g
    (Meter.evaluate I A x).out (Meter.evaluate I A y).out q η)
    (le : plan.n ≤ n) (U : Motion V) (ls hs bs : List (List (Trip V))) :
    Sim n w (allExtensions T k n c m b I plan f g (Meter.evaluate I A x).out
      (Meter.evaluate I A y).out j q U ls hs bs)
      (Evaluation.allExtensions I A plan x y η j m U ls hs bs) := by
  unfold allExtensions Evaluation.allExtensions
  apply sim_collect
  intro ts
  apply sim_collect
  intro us
  apply sim_charge_if
  intro l
  apply sim_collect
  have z : (Evaluation.interleave U ts us).out.last.length ≤ n := by
    simp only [Evaluation.interleave,Evaluation.weight,List.length_append] at l ⊢
    omega
  exact r.reserve le z

end Mixing

end Orienteering.Binary
