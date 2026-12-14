import Orienteering.BinaryPlainPair

namespace Orienteering.Binary

namespace Plain
open Bits Growth
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Param
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A : V → Bool} {orig u v z : V}
    {π : Fraction × Fraction} {θ : Rat × Rat} {zs₀ : List (Fraction × Fraction)}
    {js : List Forest.InputJob} {ps : List Param.Job}

def rows (T : Tables V) (k m : Nat) (u v : V) (q : Fraction) (ok : ∃ I B, Data k T I B)
    (zs : List (Fraction × Fraction)) :=
  many (pair T k (Forest.gridWidth k) m u v q ok) zs

def rowsCost (n k m : Nat) :=
  manyCost (Param.gridCount k) (pairCost n k (Forest.gridWidth k) m)
    (Evaluation.useRate n 1 0 64 m 1 4)

theorem rows_spec (d : Data k T I B) (ok : ∃ I B, Data k T I B)
    (s : Holds k q η) (f : 2 ≤ k) (u v : V)
    (e : Paired (Forest.Two (Forest.gridWidth k)) zs₀ (neighbors (grid ps L η m)))
    (n : (neighbors (grid ps L η m)).length ≤ Param.gridCount k) :
    let z := rows T k m u v q ok zs₀
    let x := Evaluation.plainRows I (terminals u v) u v η η m (neighbors (grid ps L η m))
    z.out = x.out ∧ z.work ≤ rowsCost I.vertices.length k m ∧
      x.out.length ≤ Evaluation.plainRate I.vertices.length m (Param.gridCount k) := by
  have r := Evaluation.plain_rows_le I (terminals u v) u v η n
  have t := Queries.paired_collect (f:=pair T k (Forest.gridWidth k) m u v q ok)
      (g:=fun a : Rat × Rat => Evaluation.useMotion I (terminals u v) (plainPlan u v)
        (bareScheme η) a.1 a.2 η 64 m (stationary V))
      (m:=pairCost I.vertices.length k (Forest.gridWidth k) m)
      (k:=Evaluation.useRate I.vertices.length 1 0 64 m 1 4) e n (fun _ _ a h => by
        have z := ordered_gap (top_nonnegative L ps) (neighbor_pair.mp a)
        exact pair_spec d ok s f u v h z.low (Rat.le_trans z.low z.order) m)
  exact ⟨t.1,t.2,r.size⟩

end Plain

end Orienteering.Binary
