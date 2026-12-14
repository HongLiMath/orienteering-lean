import Orienteering.BinaryWalkTotals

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

def pruned (I : Instance V) (T : Tables V) (k n j : Nat) (tree : Wood V)
    (rules : List (V → Bool)) (xs : List V) :=
  let v := Evaluation.treePass I tree [] rules j xs
  let r := tally T (k+n) v.out.1
  (⟨r.out,Movement.scale k*v.work+r.work+4⟩ : Eval _)

def prunedCost (k n j : Nat) := Movement.scale k*Evaluation.treePassRate n j+tallyCost (k+n)+4

theorem pruned_spec (u : Data k T I B) (hi : I.vertices.length ≤ n)
    (hf : tree.links.length ≤ n) (num : rules.length ≤ n) (len : xs.length ≤ n) (j : Nat) :
    let y := pruned I T k n j tree rules xs
    Holds (width (k+n)) y.out (Evaluation.prunedScore I tree rules j xs).out ∧
      y.work ≤ prunedCost k n j := by
  have d : Wood.Measure.Sizes I tree [] rules n := ⟨hi,hf,Nat.zero_le _,num⟩
  obtain ⟨e,_,q⟩ := Evaluation.tree_pass_le d len j
  obtain ⟨v,w⟩ := tally_spec (xs:=(Evaluation.treePass I tree [] rules j xs).out.1)
    u (Nat.le_add_right k n) (by omega)
  exact ⟨v,Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ q) w) _⟩

def improves (I : Instance V) (T : Tables V) (k n j : Nat)
    (tree nextTree : Wood V) (rules : List (V → Bool)) (xs : List V) :=
  let v := pruned I T k n j tree rules xs
  let r := pruned I T k n j nextTree rules xs
  let a := less (width (k+n)+1) v.out r.out
  (⟨a.out,v.work+r.work+a.work+6⟩ : Eval _)

def improvesCost (k n j : Nat) :=
  prunedCost k n j+prunedCost k n j+lessCost (width (k+n)+1)+6

theorem improves_spec (u : Data k T I B) (hi : I.vertices.length ≤ n)
    (hf : tree.links.length ≤ n) (hg : nextTree.links.length ≤ n)
    (num : rules.length ≤ n) (len : xs.length ≤ n) (j : Nat) :
    let y := improves I T k n j tree nextTree rules xs
    (y.out = true ↔ (Evaluation.prunedScore I tree rules j xs).out <
      (Evaluation.prunedScore I nextTree rules j xs).out) ∧ y.work ≤ improvesCost k n j := by
  obtain ⟨a,b⟩ := pruned_spec u hi hf num len j
  obtain ⟨c,d⟩ := pruned_spec u hi hg num len j
  refine ⟨a.lt c,?_⟩
  simp only [improves,improvesCost,less_work]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add b d) _) _
end Mixing

end Orienteering.Binary
