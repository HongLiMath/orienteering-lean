import Orienteering.BinaryPlainItems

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

def lower (u : Packet V) (k : Nat) (e : DP.Arc V) :=
  (⟨submit u.i u.j u.y u.restore e,Queries.comparisons k*(e.emit.length+1)⟩ : Eval _)

def send (k m : Nat) (q : Fraction) (zs : List (Fraction × Fraction))
    (u : Packet V) (ok : ∃ I B, Data k u.table I B) :=
  let a := rows u.table k m u.x u.y q ok zs
  let b := visit (lower u k) a.out
  (⟨b.out,a.work+b.work+6⟩ : Eval _)

def sendCost (n k m : Nat) :=
  rowsCost n k m+visitCost (Evaluation.plainRate n m (gridCount k))
    (Queries.comparisons k*(Completion.Payload.plainSize n+1))+6

theorem send_spec (d : Valid k z₀ r₀) (ok : ∃ I B, Data k z₀.table I B)
    (s : Holds k q η) (f : 2 ≤ k)
    (e : Paired (Forest.Two (Forest.gridWidth k)) zs₀ (neighbors (grid ps L η m)))
    (t : (neighbors (grid ps L η m)).length ≤ gridCount k) :
    let n := r₀.data.vertices.length
    let z := send k m q zs₀ z₀ ok
    let y := Evaluation.sendPlain η η m (neighbors (grid ps L η m)) r₀
    z.out = y.out ∧ z.work ≤ sendCost n k m ∧
      y.out.length ≤ Evaluation.plainRate n m (gridCount k) := by
  obtain ⟨a,b,c⟩ := rows_spec d.table ok s f z₀.x z₀.y e t
  have h := visit_work (f:=lower z₀ k) (m:=Queries.comparisons k*
      (Completion.Payload.plainSize r₀.data.vertices.length+1)) (fun x mem => by
    rw [Evaluation.plain_rows_eq _ _ _ _ _ _ L m 1 1 ps] at mem
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Completion.Payload.plain_whole mem))) c
  simp only [send,a,Evaluation.sendPlain,Evaluation.charged,Meter.walk_out,List.length_map]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add b h) _,?_⟩
  · simp only [visit_out,lower,Evaluation.submitPlain,d.x,d.y,d.i,d.j,d.restore]
  · rw [d.x,d.y] at c
    exact c

end Plain

end Orienteering.Binary
