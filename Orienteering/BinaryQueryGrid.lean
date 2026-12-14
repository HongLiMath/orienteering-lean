import Orienteering.BinaryQueryPairs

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

def raw (par : Parameters) (k N : Nat) (u : Packet V)
    (ok : ∃ I B, Data k u.input.table I B) (p q : Fraction) (js : List Forest.InputJob) :=
  let v := Movement.grid par k N u.input p q (countAt par N) js
  let z := allPairs par k N u ok q v.out
  (⟨z.out,v.work+z.work+6⟩ : Eval _)

def rawCost (par : Parameters) (k N : Nat) :=
  Movement.gridCost par k N+allCost par k N+6

theorem raw_spec (v : Valid k u req) (ok : ∃ I B, Data k u.input.table I B)
    (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M)
    (jobs : Forest.HasJobs k js (entries.map fun r=>r.asQuery.task))
    (l : Holds k p L) (tick : Holds k q η) (m : countAt par N ≤ k)
    (num : entries.length ≤ k) :
    let y := raw par k N u ok p q js
    let steps := (Evaluation.pricePairs entries L η (countAt par N)).out
    y.out = (Evaluation.rawRows par req.asQuery L η (countAt par N) steps).out ∧
      y.work ≤ rawCost par k N ∧
      steps.length ≤ gridCount k := by
  obtain ⟨d,w⟩ := Movement.grid_spec jobs v.input l tick m num a e
  have len := (jobs.request_pairs l tick m num).2.2
  obtain ⟨eq,t⟩ := all_pairs v ok a e d len tick
  exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add w t) _,len⟩

end Queries

end Orienteering.Binary
