import Orienteering.BandGeneratePrices

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

variable [DecidableEq V]

/-- Here a permanent predicate is specified by its values on the
ordered vertex table. The flags in each row realize that table. -/
def resume (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  let table := (inputs I a R x y k).out
  let m := ticks I.vertices.length
  let t := beta R
  let M := Whole.disk I x t
  let J := focused I x M
  let main := (table.1.flatMap fun row =>
    let ds := row.1
    if row.2.2 then
      (rates J (predicate I row.2.1) x m).flatMap (fullFlags I x y M (m+1) ds row.2.1)
    else []).map (tidy x y)
  let inner := if pos : 0 < R then
    let nn := (beta_small pos).1
    (table.2.flatMap fun (e,rows) =>
      let J := common I (I.d a) x [e.1,e.2] t nn
      rows.flatMap fun row =>
        let ds := row.1
        if row.2.2 then
          (rates J (predicate I row.2.1) x m).flatMap
            (innerFlags I a x y e.1 e.2 t nn (m+1) ds row.2.1)
        else []).map (tidy x y)
    else []
  main ++ inner

theorem resume_eq (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    resume I a R x y k = Whole.schedule I a R x y k := by
  rw [← use_eq, useTables,resume]
  simp only [inputs,prepare_eq,walk_out,checkInner,annotate_eq,List.flatMap_map,Shared.pricesFor,
    predicate_eq,fullFlags_eq,innerFlags_eq]

/-- Only the preparation of the two collections is timed here. -/
theorem preparation_bound (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a : V) (R : Rat) (x y : V),
      resume I a R x y k = Whole.schedule I a R x y k ∧
      (inputs I a R x y k).work ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := input_poly k
  exact ⟨C,d,fun _ _ I a R x y => ⟨resume_eq I a R x y k,
    Nat.le_trans (inputs_bound I a R x y k) (h _)⟩⟩

end Generate

end Orienteering.Discount.Carve.Band.Boundary
