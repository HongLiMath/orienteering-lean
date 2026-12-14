import Orienteering.BinaryExtensionMenus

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

def allMenus (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a d : Growth.Record V) (j : Nat) (q : Fraction)
    (v : Motion V) (ls hs bs : List (List (Trip V))) :=
  let u := endList T k n I plan a j v.first ls
  let z := endList T k n I plan d j v.last hs
  let e := makeMenu T k n c m b I plan f g a d j q v.steps v.last
  let t := allExtensions T k n c m b I plan f g a d j q v ls hs bs
  Evaluation.charged 9
    (Evaluation.joinRows (Evaluation.joinRows (Evaluation.joinRows u z) e) t)

theorem PairReady.all_menus (r : PairReady T I k n j w c m b f g
    (Meter.evaluate I A x).out (Meter.evaluate I A y).out q η)
    (le : plan.n ≤ n) (cfg : Scheme V) (sz : U.last.length ≤ n) :
    Sim n w (allMenus T k n c m b I plan f g (Meter.evaluate I A x).out
      (Meter.evaluate I A y).out j q U (Evaluation.loadPool I A cfg x j).out
      (Evaluation.loadPool I A cfg y j).out (Evaluation.loadBank I A cfg x y j).out)
      (Evaluation.useMotion I A plan cfg x y η j m U) := by
  unfold allMenus Evaluation.useMotion
  apply Sim.pre
  · apply Sim.join
    · apply Sim.join
      · exact (r.toReady.ends le A x _ _).join (r.toReady.ends le A y _ _)
      · exact r.menu le U.steps sz
    · exact r.extensions le U _ _ _
  · exact Nat.le_trans (Nat.le_add_left ..) (unit_le ..)

end Mixing

end Orienteering.Binary
