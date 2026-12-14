import Orienteering.TreeCrossings

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Prune Growth.Param Growth.Param.Wood
variable {f : Wood V} {D : Region V} {b : Block V} {all top : List (Block V)}

variable {c r : Block V} {io : Bool} {xs : List V} {A : V × V → Rat}


def endOf (io : Bool) (e : V × V) : V := if io then e.1 else e.2

/-- The endpoint list retains occurrences. At expansion time each
entrance list and each exit list has exactly one element. -/
def visits (b : Block V) (io : Bool) (es : List (V × V)) :=
  (es.map (endOf io)).filter b.mask

def ones {U : Type} (_ : U) : Rat := 1

section
omit [DecidableEq V]

theorem visits_total (b : Block V) (io : Bool) (es : List (V × V)) (g : V → Rat) :
    total g (visits b io es) =
      total (fun e => if b.mask (endOf io e) then g (endOf io e) else 0) es := by
  unfold visits
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.filter_cons,total,← ih]
    split
    · rfl
    rw [Rat.zero_add]

theorem visits_size (b : Block V) (io : Bool) (es : List (V × V)) :
    ((visits b io es).length : Rat) = flowAt id es ones b io := by
  have aux (xs : List V) : (xs.length : Rat) = total ones xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.length_cons,Rat.natCast_add,ih,total,ones]; grind
  rw [aux,visits_total]
  apply congr_total
  intro e _
  simp only [ones,bit,endOf,id,Rat.one_mul]

theorem visits_single (bal : Balance id es top qs ones) (m : b ∈ top) (io : Bool) :
    ∃ x, visits b io es = [x] ∧ b.mask x := by
  have len : (visits b io es).length = 1 := by
    have cast := (visits_size b io es).trans (bal.unit _ m io)
    exact Rat.natCast_inj.mp cast
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp len
  have mem : x ∈ visits b io es := by simp [eq]
  exact ⟨x,eq,(List.mem_filter.mp mem).2⟩

theorem load_external (out : Outside id es top) (m : b ∈ top) (inc : Within c b)
    (inp : visits b false es = [x]) (outp : visits b true es = [y]) :
    load c es = bit (c.mask x) + bit (c.mask y) := by
  let g := fun v => bit (c.mask v)
  have eq : load c es = total g (visits b false es) + total g (visits b true es) := by
    rw [visits_total,visits_total,← Prune.Path.add_sum]
    apply congr_total
    intro e me
    have ex := out b m e me
    have l := inc e.1
    have r := inc e.2
    simp only [external,id] at ex
    simp only [crosses,endOf,g,bit,if_true,Bool.false_eq_true,if_false]
    cases hx : c.mask e.1 <;> cases hy : c.mask e.2 <;> grind
  rw [eq,inp,outp]
  simp [total,g,Rat.add_zero]

theorem Trail.flux (p : Trail x y es) (m : V → Bool) :
    demand es m = bit (m x) - bit (m y) := by
  induction p with
  | nil => simp only [demand,total]; grind
  | cons _ ih => unfold demand at *; simp only [total]; grind

end

end Orienteering.Discount
