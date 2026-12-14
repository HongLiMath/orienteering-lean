import Orienteering.BandSearchTable

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary.Whole.Sweep.Metered Poly
variable (s : Settings V) (I : Instance V) (w : Guess V)

def tables : Meter.Result (List (Row V)) :=
  let p := prepare I s
  let jobs := p.out.map fun u => job I u.fixed
  let q := Meter.walk (fun u => evaluate s I u jobs) p.out
  ⟨q.out,p.work+p.out.length*5+q.work+5⟩

theorem tables_eq :
    (tables s I).out = (active s I).map fun u =>
      (⟨I.vertices.map u.fixed,Cuts.catalog I u.fixed (taskList s I) s.limit (mesh s I) s.m,
        (neighbors (grid (taskList s I) s.limit (mesh s I) s.m)).map
          (Windows.capture I u.fixed)⟩ : Row V) := by
  simp only [tables,(prepare_eq ..).1,Meter.walk_out,evaluate_eq,taskList]

theorem masks_eq : (tables s I).out.flatMap Row.masks = cuts s I := by
  rw [tables_eq,List.flatMap_map]
  rfl

def tablesCost (M U m N : Nat) :=
  setupCost M U N + guessesBound M U N*5 +
    (guessesBound M U N*(rowCost M U m N+2)+1)+5

theorem tables_le :
    (tables s I).work ≤ tablesCost s.M s.U s.m I.vertices.length := by
  have a := active_count s I
  have p := prepare_eq I s
  have q := Meter.walk_work (fun u => evaluate s I u (taskList s I)) (active s I)
    (fun u mem => evaluate_le s I u mem)
  simp only [tables,p.1]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add p.2 (Nat.mul_le_mul_right _ a))
    (Nat.le_trans q (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _))) _

theorem size_poly (M U : Nat) {f : Nat → Nat} (p : Poly f) :
    Poly (fun N => size M U (f N) N) :=
  (input.plus (guesses_poly M U)).plus p

theorem row_poly (M U : Nat) {f : Nat → Nat} (p : Poly f) :
    Poly (fun N => rowCost M U (f N) N) := by
  have q := size_poly M U p
  exact ((((input.times (constant (2*M+2*U+4+2))).plus (constant 1)).plus
    (Fields.catalog_poly p q)).plus (composed Fields.jobCost_poly q)).plus (constant 8)

theorem tables_poly (M U : Nat) {f : Nat → Nat} (p : Poly f) :
    Poly (fun N => tablesCost M U (f N) N) :=
  (((setupCost_poly M U).plus ((guesses_poly M U).times (constant 5))).plus
    (((guesses_poly M U).times ((row_poly M U p).plus (constant 2))).plus
      (constant 1))).plus (constant 5)

theorem tables_bound (M U : Nat) {f : Nat → Nat} (p : Poly f) :
    ∃ c d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (s : Settings V),
      s.M = M → s.U = U → s.m = f I.vertices.length →
      (tables s I).work ≤ c*(I.vertices.length+1)^d := by
  obtain ⟨c,d,h⟩ := tables_poly M U p
  refine ⟨c,d,?_⟩
  intro V _ I s hm hu hf
  apply Nat.le_trans (tables_le s I)
  rw [hm,hu,hf]
  exact h _

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
