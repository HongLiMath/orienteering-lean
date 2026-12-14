import Orienteering.BinaryPriceGridPoly

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}
variable {J : InputJob} {P : Param.Job} {js : List InputJob} {ps : List Param.Job}

def neighbors : List Fraction → List (Fraction × Fraction)
  | [] => []
  | [_] => []
  | p::q::qs => (p,q)::neighbors (q::qs)

def Two (k : Nat) (p : Fraction × Fraction) (x : Rat × Rat) :=
  Holds k p.1 x.1 ∧ Holds k p.2 x.2

theorem neighbors_spec (a : Paired (Holds k) rs xs) :
    Paired (Two k) (neighbors rs) (Param.neighbors xs) := by
  induction a with
  | nil => exact .nil
  | cons d e ih =>
    cases e with
    | nil => exact .nil
    | cons b _ => exact .cons ⟨d,b⟩ ih

theorem HasJob.size (h : HasJob k J P) : P.data.vertices.length ≤ k := by
  cases h with | make a _ => exact a.size

theorem HasJobs.params (h : HasJobs k js ps) (l : m ≤ k) (e : ps.length ≤ k) :
    Param.Size ps m k := by
  refine ⟨e,l,?_⟩
  clear e
  induction h with
  | nil => simp
  | cons a _ ih => exact List.forall_mem_cons.mpr ⟨a.size,ih⟩

def pricePairs (k : Nat) (js : List InputJob) (p q : Fraction) (m : Nat) :=
  let r := grid k js p q m
  (⟨neighbors r.out,r.work+16*(js.length+r.out.length+1)⟩ : Eval _)

def pairsCost (k : Nat) := gridCost k+16*(k+Param.gridCount k+1)

theorem HasJobs.pairs_spec (h : HasJobs k js ps) (v : Holds k p limit)
    (s : Holds k q η) (l : m ≤ k) (e : ps.length ≤ k) :
    let z := pricePairs k js p q m
    Paired (Two (gridWidth k)) z.out (Param.neighbors (Param.grid ps limit η m)) ∧
    z.work ≤ pairsCost k := by
  obtain ⟨r,c⟩ := h.grid_spec v s l e
  have u := Nat.le_trans (Nat.le_of_eq r.length) (Param.grid_count (h.params l e) limit η)
  have a := Nat.le_trans (Nat.le_of_eq h.length) e
  exact ⟨neighbors_spec r,Nat.add_le_add c (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.add_le_add a u)))⟩

open Poly
theorem pairs_poly : Poly pairsCost :=
  (grid_poly Poly.input).plus ((constant 16).times
    ((Poly.input.plus Param.grid_poly).plus (constant 1)))

end Forest

end Orienteering.Binary
