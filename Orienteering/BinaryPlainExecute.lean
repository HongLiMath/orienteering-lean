import Orienteering.BinaryPlainDerive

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

theorem execute_spec (d : Data k T I B) (a : Fields.Correct k I R cfg a₀) (orig v : V)
    (ok : Ready (width cfg I.vertices.length k) T orig v a₀ (cfg.wholeBook I orig v R).ports) :
    let n := I.vertices.length
    let b := cfg.wholeBook I orig v R
    let z := execute T (width cfg n k) n orig v a₀ b.ports ok
    z.out = Evaluation.emitted b ∧ z.work ≤ executeCost cfg n k := by
  let n := I.vertices.length
  let w := width cfg n k
  let b := cfg.wholeBook I orig v R
  let y := Evaluation.plainItems I orig v R b.limit b.ports
  have e : k ≤ w := by unfold w width;omega
  have f : 2 ≤ w := Nat.le_add_left ..
  obtain ⟨p,t,l⟩ := derive d a orig v
  have r := checked p ok
  have eq : y.out.map (Evaluation.Plain.query b.mesh (Accuracy.rounds n)) = b.queries :=
    Evaluation.items_eq I orig v R b.limit b.mesh b.ports
  have s : Holds w a₀.lim b.limit := a.lim.mono e
  have m : Holds w a₀.step b.mesh := a.step.mono e
  have z : b.times ≤ w := Nat.le_trans a.ordinary e
  obtain ⟨out,c⟩ := dispatch_spec (n:=n) r f eq s m z l
    (fun _ mem => Evaluation.items_order I orig v R b.limit b.ports mem)
  have count := Nat.le_trans (Nat.le_of_eq p.length) l
  exact ⟨out,Nat.add_le_add (Nat.add_le_add t c) (Nat.mul_le_mul_left _
    (Nat.succ_le_succ count))⟩

end Plain

end Orienteering.Binary
