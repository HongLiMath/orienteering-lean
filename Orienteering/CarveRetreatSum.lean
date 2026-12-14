import Orienteering.CarveRetreat

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

theorem retreat_head (I : Instance V) (a x : V) (xs : List V) :
    retreat I a xs ≤ retreat I a (x::xs) := by
  cases xs with
  | nil => exact Rat.le_refl
  | cons y ys =>
    change retreat I a (y::ys) ≤ descent (I.d a x) (I.d a y) + retreat I a (y::ys)
    unfold descent
    split <;> grind

theorem retreat_nn (I : Instance V) (a : V) (vs : List V) : 0 ≤ retreat I a vs := by
  induction vs with
  | nil => exact Rat.le_refl
  | cons x xs ih => exact Rat.le_trans ih (retreat_head ..)

theorem retreat_prefix (I : Instance V) (a : V) (xs ys : List V) :
    retreat I a xs ≤ retreat I a (xs ++ ys) := by
  induction xs with
  | nil => exact retreat_nn ..
  | cons x xs ih =>
    cases xs with
    | nil => exact retreat_nn ..
    | cons y zs =>
      simp only [List.cons_append]
      change descent (I.d a x) (I.d a y) + retreat I a (y::zs) ≤
        descent (I.d a x) (I.d a y) + retreat I a (y::(zs++ys))
      simp only [List.cons_append] at ih
      grind

theorem retreat_infix (I : Instance V) (a : V) (sub : List.IsInfix xs vs) :
    retreat I a xs ≤ retreat I a vs := by
  obtain ⟨ls,rs,rfl⟩ := sub
  rw [List.append_assoc]
  induction ls with
  | nil => exact retreat_prefix ..
  | cons x ls ih => exact Rat.le_trans ih (retreat_head ..)

end Orienteering.Discount.Carve.Scales
