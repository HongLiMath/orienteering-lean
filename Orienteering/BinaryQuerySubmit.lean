import Orienteering.BinaryQueryTrace

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}

def send (par : Parameters) (k N : Nat) (u : Packet V)
    (ok : ∃ I B, Data k u.input.table I B) (p q : Fraction) (js : List Forest.InputJob) :=
  let v := raw par k N u ok p q js
  let z := visit (lower u k) v.out
  (⟨z.out,v.work+z.work+6⟩ : Eval _)

def sendCost (par : Parameters) (k N : Nat) :=
  rawCost par k N+visitCost (number par k N) (comparisons k*(Evaluation.traceCap par N+1))+6

theorem send_spec (v : Valid k u req) (ok : ∃ I B, Data k u.input.table I B)
    (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M)
    (jobs : Forest.HasJobs k js (entries.map fun r=>r.asQuery.task))
    (l : Holds k p L) (tick : Holds k q η) (m : countAt par N ≤ k)
    (num : entries.length ≤ k) :
    let y := send par k N u ok p q js
    let steps := (Evaluation.pricePairs entries L η (countAt par N)).out
    let r := Evaluation.sendRows par req.asQuery L η (countAt par N) steps
    y.out = r.out ∧ y.work ≤ sendCost par k N ∧ r.out.length ≤ number par k N := by
  obtain ⟨d,t,s⟩ := raw_spec v ok a e jobs l tick m num
  have len := rows_length a e s
  have z := visit_work (f:=lower u k) (m:=comparisons k*(Evaluation.traceCap par N+1))
    (fun x hx=>Nat.mul_le_mul_left _ (Nat.succ_le_succ (trace a entries L η x hx))) len
  simp only [send,d,Evaluation.sendRows,Evaluation.charged,Meter.walk_out,List.length_map]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add t z) _,len⟩
  simp only [visit_out,lower_eq v]
  rfl

end Queries

end Orienteering.Binary
