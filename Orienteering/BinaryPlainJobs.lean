import Orienteering.BinaryPlainSubmit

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

structure Checked (k : Nat) (V : Type) [DecidableEq V] where
  packet : Packet V
  ok : ∃ I B, Data k packet.table I B

def check (k : Nat) : (us : List (Packet V)) → Sound k us → List (Checked k V)
  | [],_ => []
  | u::us,h => ⟨u,h u List.mem_cons_self⟩ :: check k us (fun v e=>h v (List.mem_cons_of_mem _ e))

def Describes (x : Checked k V) (r : Evaluation.Plain V) := Valid k x.packet r

theorem checked (p : Paired (Valid k) us rs) (h : Sound k us) :
    Paired Describes (check k us h) rs := by
  induction p with
  | nil => exact .nil
  | cons e _ ih =>
    rw [check]
    exact .cons e (ih _)

def Checked.job (z : Checked k V) := Forest.pack z.packet.table [z.packet.x,z.packet.y]

variable {cs : List (Checked k V)} {book : Book V}

theorem jobs (h : Paired Describes cs rs) (t : 2 ≤ k) (η : Rat) (i : Nat) :
    Forest.HasJobs k (cs.map Checked.job) (rs.map fun z => (Evaluation.Plain.query η i z).task) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    unfold Describes at a
    rw [List.map_cons,List.map_cons,Checked.job,a.x,a.y]
    exact .cons (.make a.table (Fields.terminal_flags t _ _)) ih

theorem task_spec (h : Paired Describes cs rs) (t : 2 ≤ k)
    (eq : rs.map (Evaluation.Plain.query book.mesh i) = book.queries) :
    Forest.HasJobs k (cs.map Checked.job) book.tasks := by
  rw [Book.tasks,← eq,List.map_map]
  exact jobs h t book.mesh i

def dispatch (k m : Nat) (p q : Fraction) (cs : List (Checked k V)) :=
  let x := Forest.pricePairs k (cs.map Checked.job) p q m
  let z := many (fun v : Checked k V => send k m q x.out v.packet v.ok) cs
  (⟨z.out,x.work+z.work+16*(cs.length+1)⟩ : Eval _)

def dispatchCost (n k m : Nat) :=
  Forest.pairsCost k+manyCost k (sendCost n k m) (Evaluation.plainRate n m (gridCount k))+
    16*(k+1)

end Plain

end Orienteering.Binary
