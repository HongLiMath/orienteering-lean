import Orienteering.BinarySuccessive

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

def mixedTable (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a : Growth.Record V) (flags : List (V → Bool)) (j : Nat) (q : Fraction) :=
  let z := Evaluation.screen plan.H j flags
  Evaluation.charged z.work (Evaluation.allBlocks I a.periods a.last j
    (fun xs => successive T k n c m b I plan f g a z.out j xs q m))

def returnRows (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a d : Growth.Record V) (j : Nat) (q : Fraction) :=
  let w := Evaluation.matchingRules I a d j
  let u := expandBlocksAt T k n I plan a.periods a.last j
  let v := mixedTable T k n c m b I plan f g a w.out j q
  let y := returned T k n I plan a d j w.out
  let z := expandBlocksAt T k n I plan d.periods d.last j
  Evaluation.charged w.work
    (Evaluation.joinRows (Evaluation.joinRows (Evaluation.joinRows u v) y) z)

theorem PairReady.table (r : PairReady T I k n j w c m b f g a d q η)
    (le : plan.n ≤ n) (sz : plan.H.length ≤ n) (flags : List (V → Bool)) :
    Sim n w (mixedTable T k n c m b I plan f g a flags j q)
      (Evaluation.mixedTable I plan a d flags j η m) := by
  unfold mixedTable Evaluation.mixedTable
  apply Sim.charge
  apply sim_blocks
  exact fun xs => r.times le sz _ xs (Nat.le_refl m)

theorem PairReady.return_rows (r : PairReady T I k n j w c m b f g a d q η)
    (le : plan.n ≤ n) (sz : plan.H.length ≤ n) :
    Sim n w (returnRows T k n c m b I plan f g a d j q)
      (Evaluation.returnRows I plan a d j η m) := by
  unfold returnRows Evaluation.returnRows
  apply Sim.charge
  exact (((r.toReady.expand le a.periods a.last).join (r.table le sz _)).join
    (r.toReady.returned_sim le a d _)).join (r.toReady.expand le d.periods d.last)

end Mixing

end Orienteering.Binary
