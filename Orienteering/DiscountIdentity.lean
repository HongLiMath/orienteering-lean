import Orienteering.ReopenAll

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


def residual (d : V × V → Rat) (bs : List (Block V)) (e : V × V) :=
  d e - total (fun b => b.weight * crosses b e) bs

omit [DecidableEq V]

theorem residual_sum (d : V × V → Rat) (bs : List (Block V)) (es : List (V × V)) :
    total (residual d bs) es = total d es - total (fun b => b.weight * load b es) bs := by
  unfold residual load
  rw [Prune.sum_sub,swap es bs (fun e b => b.weight * crosses b e)]
  simp only [total_scale]

theorem due_eq (d : V × V → Rat) (bs : List (Block V)) (es : List (V × V)) :
    due (residual d bs) bs es = objective d bs 1 es := by
  unfold due objective
  rw [residual_sum]
  simp only [Rat.mul_one]
  induction bs with
  | nil => simp only [total]; grind
  | cons b bs ih =>
    simp only [total,penalty] at ih ⊢
    split <;> grind

theorem penalty_scale {T a : Rat} (b : Block V) (pos : 0 < T) (l : Rat) (eq : T*a = 1) :
    T * penalty b (a*l) =
      b.weight*l - b.weight*(if l ≤ 2*T then l else 2*T) := by
  have mul : T * (a*l) = l := by rw [← Rat.mul_assoc,eq,Rat.one_mul]
  have iff : a*l ≤ 2 ↔ l ≤ 2*T := by
    constructor
    · intro le
      have := Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt pos)
      grind
    intro le
    exact Rat.le_of_mul_le_mul_right (by grind) pos
  unfold penalty
  by_cases h : l ≤ 2*T
  · rw [if_pos h,if_pos (iff.mpr h)]; grind
  rw [if_neg h,if_neg (fun k => h (iff.mp k))]
  grind

theorem scaled_bill {T a : Rat} (pos : 0 < T) (eq : T*a = 1) (d : V × V → Rat)
    (bs : List (Block V)) (es : List (V × V)) :
    T * bill id (residual d bs) es bs (fun _ => a) = objective d bs T es := by
  simp only [bill,mass,id,objective,total_scale,Rat.mul_add,← Rat.mul_assoc,eq,Rat.one_mul]
  rw [residual_sum,← total_scale]
  have bound := congr_total bs (fun b _ => penalty_scale b pos (load b es) eq)
  unfold load at *
  rw [bound,Prune.sum_sub]
  grind

end Orienteering.Discount
