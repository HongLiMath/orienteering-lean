import Orienteering.BandRestoreWalk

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

variable {g : Growth.Record V}
def baseCost (n j : Nat) := promoteLimit n j + Recovery.recoverCost n + 4
def deletedCost (n j : Nat) := promoteLimit n j + (n*(Recovery.recoverCost n +2)+1)+4

theorem base_le (h : Wood.Measure.Fits J H H g.periods n) (j : Nat) (x y : V) :
    (base j J x y g H).work ≤ baseCost n j := by
  have len : (sets j J g H none).out.1.length ≤ n := by
    rw [sets,original_eq]
    exact Nat.le_trans (sweep_size (finish J H g.periods) (rules H g.periods) _ _) h.vertices
  exact Nat.add_le_add_right (Nat.add_le_add (restore_le h _ _ _)
    (Recovery.recover_le h.vertices h.first len x y)) _

theorem deleted_le (h : Wood.Measure.Fits J H H g.periods n) (j : Nat) (x y : V)
    (p : V → Bool) :
    (deleted j J x y g H p).work ≤ deletedCost n j := by
  obtain ⟨num,size⟩ := sizes j J x y g H p
  refine Nat.add_le_add_right (Nat.add_le_add (restore_le h _ _ _) ?_) _
  refine Nat.le_trans (Growth.Meter.walk_work _ _ ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans num h.vertices)) _)
  exact fun d m => Recovery.recover_le h.vertices h.first (Nat.le_trans (size d m) h.vertices) x y

theorem deleted_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => deletedCost (f n) (g n)) := by
  exact ((promote_poly p q).plus
    ((p.times ((Recovery.recover_poly p).plus (constant 2))).plus (constant 1))).plus (constant 4)

end Restore
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
