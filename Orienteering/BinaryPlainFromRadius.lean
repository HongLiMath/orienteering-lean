import Orienteering.BinaryPlainRun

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
variable {z₀ : Packet V} {r₀ : Evaluation.Plain V} {port : Port V}
    {ports : List (Port V)} {us : List (Packet V)} {rs : List (Evaluation.Plain V)}
variable {cs : List (Checked k V)} {book : Book V}
variable {cfg : Landmarks.Config} {a₀ : Fields.Numbers}

open Landmarks (settingFor)

theorem run_poly (d e : Nat) : Bivariate (runCost d e) := by
  intro n k pn pk
  let w := Fields.capacity_poly d e pn pk
  exact ((Fields.prepare_poly d e pn pk).plus (execute_poly (settingFor d e 0) pn w)).plus
    (Poly.constant 8)

theorem from_radius (d e : Nat) :
    ∃ C D : Nat, ∀ (V : Type) [DecidableEq V] (T : Tables V) (I : Instance V)
      (k : Nat) (B R : Rat) (p : Fraction) (u v : V)
      (z : Data k T I B) (a : Holds k p R),
      let c := settingFor d e R
      let h := run d e T k I.vertices.length u v p (prepared d e z a u v)
      h.out.1.2.1 = (c.draft I u v R).extraPorts ∧
      h.out.1.2.2 = (c.wholeBook I u v R).ports ∧
      h.out.2 = Evaluation.emitted (c.wholeBook I u v R) ∧
      h.work ≤ C*(I.vertices.length+k+1)^D := by
  obtain ⟨C,D,t⟩ := Bivariate.uniform (run_poly d e)
  refine ⟨C,D,?_⟩
  intro V dec T I k B R p u v z a
  obtain ⟨_,x,y,r,c⟩ := run_spec d e z a u v (prepared d e z a u v)
  exact ⟨x,y,r,Nat.le_trans c (t _ _)⟩

end Plain

end Orienteering.Binary
