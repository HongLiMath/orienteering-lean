import Orienteering.BinaryQuerySubmit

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

structure Checked (k : Nat) (V : Type) [DecidableEq V] where
  packet : Packet V
  metric : ∃ I B, Data k packet.input.table I B

def Checked.job (x : Checked k V) :=
  Forest.pack x.packet.input.table x.packet.input.flags

def DescribesRequest (x : Checked k V) (r : Request V) := Valid k x.packet r

variable {ps : List (Checked k V)}

theorem all_jobs (h : Paired DescribesRequest ps entries) :
    Forest.HasJobs k (ps.map Checked.job) (entries.map fun r => r.asQuery.task) := by
  induction h with
  | nil => exact .nil
  | cons v _ ih =>
    have a := (show Valid _ _ _ from v).input
    obtain ⟨_,d⟩ := a.data
    exact .cons (.make d a.flags) ih

def dispatch (par : Parameters) (k N : Nat) (ps : List (Checked k V)) (p q : Fraction) :=
  let js := ps.map Checked.job
  let f := fun x : Checked k V => send par k N x.packet x.metric p q js
  let z := many f ps
  (⟨z.out,z.work+12*(ps.length+1)⟩ : Eval _)

def dispatchCost (par : Parameters) (k N : Nat) :=
  manyCost k (sendCost par k N) (number par k N)+12*(k+1)

theorem dispatch_spec (h : Paired DescribesRequest ps entries)
    (shape : ∀ u ∈ entries, Shape par N u.asQuery)
    (depth : ∀ u ∈ entries, Evaluation.depthOf u.layout ≤ par.M)
    (l : Holds k p L) (tick : Holds k q η) (m : countAt par N ≤ k)
    (num : entries.length ≤ k) :
    let y := dispatch par k N ps p q
    let steps := (Evaluation.pricePairs entries L η (countAt par N)).out
    y.out = (Evaluation.dispatch par entries L η (countAt par N) steps).out ∧
      y.work ≤ dispatchCost par k N := by
  have t := all_jobs h
  have s := Nat.le_trans (Nat.le_of_eq h.length) num
  have r := paired_collect (f:=fun x : Checked k V =>
      send par k N x.packet x.metric p q (ps.map Checked.job))
    (g:=fun u : Request V => Evaluation.sendRows par u.asQuery L η (countAt par N)
      (Evaluation.pricePairs entries L η (countAt par N)).out)
    (m:=sendCost par k N) (k:=number par k N) h num
    (fun x y mem d => send_spec d x.metric (shape y mem) (depth y mem) t l tick m num)
  exact ⟨r.1,Nat.add_le_add r.2 (Nat.mul_le_mul_left _ (Nat.succ_le_succ s))⟩

end Queries

end Orienteering.Binary
