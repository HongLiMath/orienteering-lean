import Orienteering.BinaryPlainJobs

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

theorem dispatch_spec (h : Paired Describes cs rs) (f : 2 ≤ k)
    (eq : rs.map (Evaluation.Plain.query book.mesh i) = book.queries)
    (v : Holds k p book.limit) (s : Holds k q book.mesh)
    (steps : book.times ≤ k) (num : rs.length ≤ k)
    (ord : ∀ z ∈ rs, z.data.vertices.length = n) :
    let z := dispatch k book.times p q cs
    z.out = Evaluation.emitted book ∧ z.work ≤ dispatchCost n k book.times := by
  have jobs₀ := task_spec h f eq
  have l : book.tasks.length ≤ k := by rw [Book.tasks,List.length_map,← eq,List.length_map]; exact num
  obtain ⟨g,b⟩ := jobs₀.pairs_spec v s steps l
  have t := Nat.le_trans (neighbor_length _) (grid_count (jobs₀.params steps l) book.limit book.mesh)
  have c := Nat.le_trans (Nat.le_of_eq h.length) num
  let x := Forest.pricePairs k (cs.map Checked.job) p q book.times
  have r := Queries.paired_collect
    (f:=fun z : Checked k V => send k book.times q x.out z.packet z.ok)
    (g:=Evaluation.sendPlain book.mesh book.mesh book.times (neighbors book.grid))
    (m:=sendCost n k book.times) (k:=Evaluation.plainRate n book.times (gridCount k))
    h num (fun z a mem d => by
      have y := send_spec d z.ok s f g t
      rw [ord a mem] at y
      exact y)
  refine ⟨r.1.trans ?_,Nat.add_le_add (Nat.add_le_add b r.2)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ c))⟩
  simp only [Evaluation.collect_out,Book.grid,Evaluation.send_plain_eq _ _ _ _ _ i,
    Evaluation.emitted]
  rw [← eq,List.flatMap_map]

end Plain

end Orienteering.Binary
