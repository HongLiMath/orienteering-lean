import Orienteering.BinaryMarkedPair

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
open Param
variable {zs : List (Fraction × Fraction)} {js : List Forest.InputJob} {ps : List Param.Job}

def rows (T : Tables V) (k h j m i N t : Nat) (ok : ∃ I B, Data k T I B)
    (u v : V) (g : Landmarks.Guess V) (p a q : Fraction) (zs : List (Fraction × Fraction)) :=
  many (pair T k (Forest.gridWidth k) h j m i N t ok u v g p a q) zs

def rowsCost (n k h j m i N t : Nat) :=
  manyCost (gridCount k) (pairCost n k (Forest.gridWidth k) h j m i N t)
    (Evaluation.taskPairCost N t n h j m)

def rowCount (n k h j m N t : Nat) :=
  Evaluation.repeated (gridCount k) (Evaluation.taskPairCost N t n h j m)

theorem rows_spec (z : Data k T I 0) (ok : ∃ I B, Data k T I B)
    (e : Evaluation.ListsAt I (g.taskOf cfg u v) h) (y : 2*cfg.k+5 ≤ k)
    (r : Holds k p cfg.width) (s : Holds k a (Accuracy.extent I cfg.width))
    (f : Holds k q η) (j : Nat)
    (pr : Paired (Forest.Two (Forest.gridWidth k)) zs (neighbors (grid ps L η m)))
    (num : (neighbors (grid ps L η m)).length ≤ gridCount k) :
    let z₀ := rows T k h j m cfg.idx cfg.n cfg.k ok u v g p a q zs
    let arcs := (g.taskOf cfg u v).all I ps L η m
    z₀.out = arcs ∧ z₀.work ≤ rowsCost I.vertices.length k h j m cfg.idx cfg.n cfg.k ∧
      arcs.length ≤ rowCount I.vertices.length k h j m cfg.n cfg.k := by
  have l := (Evaluation.task_grid_le e num j).size
  have t := Queries.paired_collect
      (f:=pair T k (Forest.gridWidth k) h j m cfg.idx cfg.n cfg.k ok u v g p a q)
      (g:=Evaluation.taskPair I (g.taskOf cfg u v) η h j m)
      (m:=pairCost I.vertices.length k (Forest.gridWidth k) h j m cfg.idx cfg.n cfg.k)
      (k:=Evaluation.taskPairCost cfg.n cfg.k I.vertices.length h j m) pr num
      (fun _ _ o a => by
        have d := ordered_gap (top_nonnegative L ps) (neighbor_pair.mp o)
        exact pair_spec z ok e y r s f a d.low d.order j m)
  rw [Evaluation.task_grid_eq] at l
  exact ⟨t.1.trans (Evaluation.task_grid_eq ..),t.2,l⟩

end Marked

end Orienteering.Binary
