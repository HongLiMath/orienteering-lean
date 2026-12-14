import Orienteering.BinaryWindowJobs

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

def workWidth (k D H : Nat) := Carve.layers D H+1+(10+k)

def groups (par : Parameters) (T : Tables V) (k : Nat) (p : Fraction)
    (zs : List V) (plan : Carve.Plan V) :=
  let w := workWidth k par.D par.H
  let d := Geometry.read T k
  let cs := pack d w (Geometry.times w 10 ⟨p,0⟩) par.D par.H plan.starts.length plan.starts
  let js := jobs d w par.M ⟨p,0⟩ T.vertices zs plan.keep cs.out
  (⟨js.out,cs.work+js.work+8⟩ : Eval _)

def groupsCost (par : Parameters) (k : Nat) :=
  let w := workWidth k par.D par.H
  let c := readCost k
  1+par.M*packCost w c (timesCost w 0) par.M par.D (Carve.layers par.D par.H)+
    jobsCost w k c 0 par.M+8

theorem groups_spec {plan : Carve.Plan V} (d : Data k T I B) (v : Holds k p g)
    (h : zs.length ≤ par.M) (z : plan.starts.length ≤ par.M) (e : plan.keep.length ≤ par.M) :
    (groups par T k p zs plan).out =
      (plan.groups I g par.D par.H zs).map (Queries.encodeJob I.vertices) ∧
    (groups par T k p zs plan).work ≤ groupsCost par k := by
  let w := workWidth k par.D par.H
  have l : k ≤ w := by unfold w workWidth; omega
  have b : 10+k ≤ w := Nat.le_add_left ..
  have a₀ : Value k 0 ⟨p,0⟩ g := ⟨v,Nat.le_refl 0⟩
  have a₁ : Value (10+k) (timesCost w 0) (Geometry.times w 10 ⟨p,0⟩) (10*g) :=
    a₀.times (Nat.le_refl 10) b
  obtain ⟨r₁,t₁⟩ := pack_spec (D:=par.D) (H:=par.H) (read_spec d) a₁ l
    (Nat.le_refl w) z plan.starts.length
  have c := Nat.le_trans (Evaluation.clusters I (10*g) par.D par.H
    plan.starts.length plan.starts) z
  have each := (Evaluation.balls_le I (10*g) par.D par.H plan.starts.length z).2
  rw [Evaluation.balls_eq] at each
  obtain ⟨r₂,t₂⟩ := jobs_spec (read_spec d) a₀ l (by omega) d.size h e c each
  unfold w at *
  simp only [groups,d.vertices,r₁,r₂,Carve.Plan.groups]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans t₁
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ z) 1)) t₂) _⟩

end Windows

end Orienteering.Binary
