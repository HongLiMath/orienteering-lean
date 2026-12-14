import Orienteering.BinaryExchangedRows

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

def localCost (k n : Nat) :=
  Movement.scale k*n+tallyCost (k+n)+4

def comparisonCost (k n : Nat) :=
  localCost k n+localCost k n+lessCost (width (k+n)+1)+6

theorem local_pruned (u : Data k T I B)
    (l : (Evaluation.prunedScore I tree rules j xs).work ≤ n) :
    let y := pruned I T k n j tree rules xs
    Holds (width (k+n)) y.out (Evaluation.prunedScore I tree rules j xs).out ∧
      y.work ≤ localCost k n := by
  have z := unit_le I.vertices.length
    (4*(Evaluation.treePass I tree [] rules j xs).out.1.length+9)
  simp only [Evaluation.prunedScore] at l
  have e : (Evaluation.treePass I tree [] rules j xs).work ≤ n := by omega
  obtain ⟨v,w⟩ := tally_spec (xs:=(Evaluation.treePass I tree [] rules j xs).out.1)
    u (Nat.le_add_right k n) (by omega)
  exact ⟨v,Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ e) w) _⟩

theorem local_improves (u : Data k T I B)
    (l : (Evaluation.prunedScore I tree rules j xs).work +
      (Evaluation.prunedScore I nextTree rules j xs).work + 5 ≤ n) :
    let y := improves I T k n j tree nextTree rules xs
    (y.out = true ↔ (Evaluation.prunedScore I tree rules j xs).out <
      (Evaluation.prunedScore I nextTree rules j xs).out) ∧ y.work ≤ comparisonCost k n := by
  have e := Nat.le_trans (Nat.le_add_right _ 5) l
  obtain ⟨a,b⟩ := local_pruned u (Nat.le_trans (Nat.le_add_right ..) e)
  obtain ⟨c,d⟩ := local_pruned u (Nat.le_trans (Nat.le_add_left ..) e)
  refine ⟨a.lt c,?_⟩
  simp only [improves,comparisonCost,less_work]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add b d) _) _

theorem Sim.pre {X : Type} {a b : Result (List X)} (p : Sim n w a b)
    (h : i ≤ (w+1)*j) :
    Sim n w (Evaluation.charged i a) (Evaluation.charged j b) := by
  intro l
  simp only [Evaluation.charged] at l
  obtain ⟨e,t⟩ := p (by omega)
  refine ⟨e,?_⟩
  simp only [Evaluation.charged,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add h t) (unit_le ..)

theorem small_le {i j w : Nat} (u : i ≤ w) (v : 0 < j) : i ≤ (w+1)*j :=
  Nat.le_trans (Nat.le_trans u (Nat.le_succ w)) (by simpa using Nat.mul_le_mul_left (w+1) v)

end Mixing

end Orienteering.Binary
