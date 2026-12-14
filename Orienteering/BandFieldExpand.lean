import Orienteering.BandFieldCatalog

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Fields
open Growth.Completion.Restricted.Series Growth.Cuts Growth.Param.PriceGrid
variable {jobs : List Job} {d : Rat} {T : Nat → Nat}

variable {U W : Type} {op : U → Meter.Result (List W)} {items : List U} {a₀ b₀ : Nat}

def expandRows (op : U → Meter.Result (List W)) : List U → Meter.Result (List W)
  | [] => ⟨[],1⟩
  | x::xs =>
    let h := op x
    let t := expandRows op xs
    ⟨h.out++t.out,h.work+3*h.out.length+5+t.work⟩

theorem expand_eq (op : U → Meter.Result (List W)) (items : List U) :
    (expandRows op items).out = items.flatMap fun j => (op j).out := by
  induction items with
  | nil => rfl
  | cons j js ih => simp only [expandRows,List.flatMap_cons,ih]

def expandCost (n a b : Nat) := n*(a+5)+3*b+1

theorem expand_le (cap : items.length ≤ n)
    (work : ∀ x ∈ items, (op x).work ≤ a₀)
    (size : (expandRows op items).out.length ≤ b₀) :
    (expandRows op items).work ≤ expandCost n a₀ b₀ := by
  have est : (expandRows op items).work ≤
      items.length*(a₀+5)+3*(expandRows op items).out.length+1 := by
    clear cap size
    induction items with
    | nil => simp [expandRows]
    | cons x xs ih =>
      obtain ⟨h,ts⟩ := List.forall_mem_cons.mp work
      specialize ih ts
      simp only [expandRows,List.length_cons,List.length_append,Nat.succ_mul]
      omega
  exact Nat.le_trans est (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_left _ size)) _)

theorem expand_poly {i j k : Nat → Nat} (p : Poly i) (q : Poly j) (r : Poly k) :
    Poly fun n => expandCost (i n) (j n) (k n) :=
  ((p.times (q.plus (constant 5))).plus ((constant 3).times r)).plus (constant 1)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
