import Orienteering.BinaryAllMenus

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

def overhead (k c j : Nat) :=
  Movement.scale k+accessCost k+Forest.scanCost k c+unpackCost c+j+8

def factor (k n c m b j : Nat) :=
  offerWalkCost k n j+comparisonCost k n+snapshotCost k c m b n n

def runMenus (T : Tables V) (k n c m b : Nat) (ok : ∃ I B, Data k T I B)
    (plan : Completion.Plan V) (f g : Journal V) (j : Nat) (q : Fraction)
    (v : Motion V) (ls hs bs : List (List (Trip V))) :=
  let a := readJournal c f
  let d := readJournal c g
  let z := allMenus T k n c m b (instanceOf T k ok) plan f g a.out d.out j q v ls hs bs
  (⟨z.out,a.work+d.work+overhead k c j*z.work+8⟩ : Eval _)

def menusCost (k n c m b j : Nat) :=
  journalCost c n+journalCost c n+overhead k c j*((factor k n c m b j+1)*n)+8

theorem run_menus (u : Data k T I B) (ok : ∃ I B, Data k T I B)
    (r : PairReady T I k n j (factor k n c m b j) c m b f g
      (Meter.evaluate I A x).out (Meter.evaluate I A y).out q η)
    (le : plan.n ≤ n) (sz : U.last.length ≤ n)
    (bound : (Evaluation.useMotion I A plan cfg x y η j m U).work ≤ n) :
    let z := runMenus T k n c m b ok plan f g j q U (Evaluation.loadPool I A cfg x j).out
      (Evaluation.loadPool I A cfg y j).out (Evaluation.loadBank I A cfg x y j).out
    z.out = (Evaluation.useMotion I A plan cfg x y η j m U).out ∧
      z.work ≤ menusCost k n c m b j := by
  obtain ⟨e,t⟩ := read_journal r.first r.start
  obtain ⟨v,w⟩ := read_journal r.last r.stop
  obtain ⟨s,d⟩ := r.all_menus le cfg sz bound
  have h := Nat.le_trans d (Nat.mul_le_mul_left _ bound)
  simp only [runMenus,menusCost,instance_eq u ok,e,v]
  exact ⟨s,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t w)
    (Nat.mul_le_mul_left _ h)) _⟩

end Mixing

end Orienteering.Binary
