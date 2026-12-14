import Orienteering.BandRun

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Poly
variable [DecidableEq V] {A : V → Bool} {p : Nat → Nat} {lam : Rat}

def tableWork (I : Instance V) (x y : V) (k r : Nat) (A : V → Bool) (lam : Rat) :=
  generation I k + Param.visits
    (fun row : List (V × V) × List (Trip V) =>
      1 + (iterations row.1 I.vertices.length r + (arcs row.2).length))
    (runTable I x y k r A lam)

def batchBound (k : Nat) (p : Nat → Nat) (n : Nat) :=
  let e := (2*k+1)*(n+1)
  let rounds := p n * (p n * ((e+2)*(e+2)))
  generationBound k n + Refine.listBound (n*n) k *
    (1 + (rounds + (rounds*e + 3*n*n*n)))

theorem batch_poly (k : Nat) (pk : Poly p) : Poly (batchBound k p) := by
  have e := (constant (2*k+1)).times succ
  have w := e.plus (constant 2)
  have r := pk.times (pk.times (w.times w))
  have a := (((constant 3).times input).times input).times input
  exact (generation_poly k).plus ((Refine.list_poly (input.times input) k).times
    ((constant 1).plus (r.plus ((r.times e).plus a))))

theorem batch_le (k : Nat) (y : V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ w, I.d x w ≤ H) (acc : 0 < p I.vertices.length) :
    tableWork I x y k (p I.vertices.length) A lam ≤ batchBound k p I.vertices.length := by
  apply Nat.add_le_add (generation_le I k)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ ?_)
  · intro r m
    obtain ⟨ds,mem,rfl⟩ := List.mem_map.mp m
    exact Nat.add_le_add_left (row_bound mem fixed pos bound acc) 1
  rw [runTable,List.length_map]
  exact demand_count ..

theorem uniform_batch (k : Nat) (pk : Poly p) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (x y : V)
      (A : V → Bool) (lam U : Rat), A x = true → 0 ≤ lam →
      (∀ w, I.d x w ≤ U) → 0 < p I.vertices.length →
      tableWork I x y k (p I.vertices.length) A lam ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := batch_poly k pk
  exact ⟨C,d,fun _ _ _ _ y _ _ _ fixed pos bound acc =>
    Nat.le_trans (batch_le k y fixed pos bound acc) (h _)⟩

end Orienteering.Discount.Carve.Band
