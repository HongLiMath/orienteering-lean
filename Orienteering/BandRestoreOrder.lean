import Orienteering.BandRestoreAll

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

theorem base_size (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V) (H : Pairs V) :
    (base j J x y g H).out.length ≤ J.vertices.length := by
  unfold base Recovery.recover Recovery.path
  simp only [Recovery.tour_eq,Euler.walk]
  exact nodup_bound _ _ (tidy_proper x y _).1 (fun {_} _ => J.complete _)

def produceOrder (j : Nat) (J : Instance V) (x y : V) (A : V → Bool)
    (H K : Pairs V) (r : Rat) :=
  let a := base j J x y (Growth.run J A r) K
  let b := Recovery.clean x y (a.out.map (retract x (Boundary.mask J (J.d x) [] 0)))
  let t := selectAll (fun w => ⟨fresh A H w,j+5*H.length+6⟩) b.out
  Growth.Meter.Result.mk t.out (a.work+3*a.out.length+b.work+t.work+5)

theorem order_eq (j : Nat) (J : Instance V) (x y : V) (A : V → Bool)
    (H K : Pairs V) (r : Rat) :
    (produceOrder j J x y A H K r).out = order J x y A H K r := by
  simp only [produceOrder,base_eq,Recovery.clean_eq,select_out,order,rightWalk]
  rfl

def orderCost (n j : Nat) := baseCost n j + 3*n + (n*(2*n+9)+1) +
  spanWork n (j+5*n+6) + 5

theorem order_le (h : Wood.Measure.Fits J H' H' (Growth.run J A r).periods n)
    (le : H.length ≤ n) (j : Nat) (x y : V) :
    (produceOrder j J x y A H H' r).work ≤ orderCost n j := by
  let a := base j J x y (Growth.run J A r) H'
  let vs := a.out.map (retract x (Boundary.mask J (J.d x) [] 0))
  have size := Nat.le_trans (base_size j J x y (Growth.run J A r) H') h.vertices
  have len : vs.length ≤ n := by unfold vs; rw [List.length_map]; exact size
  have tidySize : (Recovery.clean x y vs).out.length ≤ n := by
    rw [Recovery.clean_eq]
    exact Nat.le_trans (tidy_sublist x y _).length_le len
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (base_le h j x y) (Nat.mul_le_mul_left _ size))
    (Nat.le_trans (Recovery.clean_le x y len) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ len) _)))
    (select_work tidySize (fun _ => Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _))) _

end Restore
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
