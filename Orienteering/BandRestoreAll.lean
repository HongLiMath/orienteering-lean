import Orienteering.BandRestoreWork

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
namespace Restore
open Wood.Measure
variable {b : Nat}

def assemble (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V) (H : Pairs V) :=
  let a := base j J x y g H
  let b := masks j H g.periods
  let w := Growth.Meter.walk (deleted j J x y g H) b.out
  Growth.Meter.Result.mk (a.out :: w.out.flatten)
    (a.work + b.work + w.work + b.out.length * (J.vertices.length+2) + 4)

theorem assemble_eq (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V) (H : Pairs V) :
    (assemble j J x y g H).out = Shared.produce J (plan J (J.d x) x y [] 0 [] H) g := by
  simp only [assemble,base_eq,Growth.Meter.walk_out,masks_eq,deleted_eq,Shared.produce,
    List.flatMap_def]
  rfl

theorem deleted_size (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V) (H : Pairs V)
    (p : V → Bool) : (deleted j J x y g H p).out.length ≤ J.vertices.length := by
  simp only [deleted,Growth.Meter.walk_out,List.length_map]
  exact (sizes j J x y g H p).1

def allCost (n j : Nat) := baseCost n j + maskWork n j +
  (n*(deletedCost n j + 2)+1) + n*(n+2)+4

theorem assemble_le {g : Growth.Record V} (h : Wood.Measure.Fits J H H g.periods n)
    (j : Nat) (x y : V) : (assemble j J x y g H).work ≤ allCost n j := by
  have len : (masks j H g.periods).out.length ≤ n := by
    rw [masks_eq]
    exact (h.sizes H g.last).rules
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (base_le h j x y) (masks_le h.frames h.second j)) ?_)
    (Nat.mul_le_mul len (Nat.add_le_add_right h.vertices _))) _
  exact Nat.le_trans (Growth.Meter.walk_work _ _ (fun p _ => deleted_le h j x y p))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)

theorem all_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => allCost (f n) (g n)) := by
  have z := ((promote_poly p q).plus (Recovery.recover_poly p)).plus (constant 4)
  have t := span_poly p (span_poly p (((constant 2).times q).plus (constant 4)))
  exact ((((z.plus t).plus ((p.times ((deleted_poly p q).plus (constant 2))).plus
    (constant 1))).plus (p.times (p.plus (constant 2)))).plus (constant 4))

end Restore
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
