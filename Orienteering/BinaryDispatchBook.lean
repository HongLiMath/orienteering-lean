import Orienteering.BinaryQueryDispatch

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

variable {ps : List (Checked k V)} {book : Book V}

theorem dispatch_book (h : Paired DescribesRequest ps entries)
    (eq : entries.map Request.asQuery = book.queries)
    (shape : ∀ u ∈ book.queries, Shape par N u)
    (depth : ∀ u ∈ book.queries, Evaluation.depthOf u.layout ≤ par.M)
    (l : Holds k p book.limit) (tick : Holds k q book.mesh)
    (m : book.times = countAt par N) (steps : book.times ≤ k) (num : entries.length ≤ k) :
    let y := dispatch par k N ps p q
    y.out = Evaluation.emitted book ∧ y.work ≤ dispatchCost par k N := by
  have mem (r : Request V) (a : r ∈ entries) : r.asQuery ∈ book.queries := by
    rw [← eq]
    exact List.mem_map_of_mem a
  have t := dispatch_spec h (fun r a=>shape _ (mem r a))
    (fun r a=>depth _ (mem r a)) l tick (m ▸ steps) num
  dsimp only at t
  have z := Evaluation.price_eq (book:=book) eq
  rw [← m,z,Evaluation.dispatch_eq par (book:=book) eq] at t
  exact t

end Queries

end Orienteering.Binary
