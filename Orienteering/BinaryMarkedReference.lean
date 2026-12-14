import Orienteering.BinaryMarkedChanges

namespace Orienteering.Binary

namespace Marked
open Bits Growth Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Growth.Completion.Virtual
open Growth.Meter (Result)
open Evaluation (charged joinRows)
open Mixing (Sim PairReady)
open Flow (Charge)
open Forest (Journal)

variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {u v orig : V} {left right : List (Charge V)} {f f' : Landmark.Proposal V}
    {d : Landmarks.Task V} {plan : Completion.Plan V} {cfg : Landmarks.Config}
    {g : Landmarks.Guess V} {π : Fraction × Fraction} {θ : Rat × Rat}
    {α β : Journal V} {r s : Growth.Record V}

/-- The order here is important. All exchanges of paths precede
the exchanges between forests, including ties in the price grid. -/
def reference (I : Instance V) (d : Landmarks.Task V) (x y η : Rat) (h j m : Nat) :=
  let a := d.entries I x
  let b := d.entries I y
  let r := (Meter.evaluate I d.activeSet x).out
  let s := (Meter.evaluate I d.activeSet y).out
  let p := Evaluation.entryEnds I d x h j a
  let q := Evaluation.entryEnds I d y h j b
  let f := Evaluation.offerTransits I d x y h j r a b
  let z := Evaluation.entryReturns I d y η h j m r s b
  joinRows (joinRows p q) (joinRows f z)

def room (N h j m t i : Nat) :=
  Evaluation.taskPairCost t i N h j m + 3*N+4*h+1

theorem reference_spec (s : Evaluation.ListsAt I d h) (lo : 0 ≤ x) (ord : x ≤ y)
    (η : Rat) (j m : Nat) :
    let n := room I.vertices.length h j m d.pairs d.samples
    let z := reference I d x y η h j m
    z.out = d.candidates I x y η m ∧ Evaluation.Fits z n ∧
      3*I.vertices.length ≤ n ∧ 4*h ≤ n ∧ d.plan.n ≤ n := by
  have e := Evaluation.task_pair_eq I d η h j m (x,y)
  have a := Evaluation.task_pair_le s lo ord η j m
  have w := a.work
  have l := a.size
  have d₀ := s.planned.rounds
  simp only [Evaluation.taskPair,charged,Evaluation.make_entries_eq] at e w l
  have r : (reference I d x y η h j m).work ≤
      Evaluation.taskPairCost d.pairs d.samples I.vertices.length h j m := by
    dsimp only [reference]
    omega
  have u : (reference I d x y η h j m).out.length ≤
      Evaluation.taskPairCost d.pairs d.samples I.vertices.length h j m := l
  exact ⟨e,⟨by unfold room;omega,by unfold room;omega⟩,by unfold room;omega,
    by unfold room;omega,by unfold room;omega⟩

end Marked

end Orienteering.Binary
