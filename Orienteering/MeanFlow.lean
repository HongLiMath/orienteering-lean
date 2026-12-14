import Orienteering.NumberArcs
import Orienteering.DiscountIdentity

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


omit [DecidableEq V] in
theorem Routes.demand_eq (h : Routes n qs es) (m : V → Bool) : demand es m = demand qs m := by
  induction h with
  | nil => rfl
  | cons p _ _ ih =>
    have t := p.flux m
    unfold demand at ih t ⊢
    rw [total_append,ih,t,total]

theorem rounds_demand (I : Instance V) (d : V × V → Rat) (qs : List (V × V)) (n : Nat)
    (K : Rat) (ps : Prices V) (k : Nat) (m : V → Bool) :
    demand (rounds I d qs n K ps k) m = (k : Rat) * demand qs m := by
  induction k generalizing ps with
  | zero => simp [rounds,demand,total,Rat.zero_mul]
  | succ k ih =>
    rw [rounds]
    have eq := (route_spec I (toll d K ps) n qs).demand_eq m
    unfold demand at eq ih ⊢
    rw [total_append,ih,response,eq,Rat.natCast_add]
    grind

omit [DecidableEq V]

def amount (T : Nat) : Rat := 1 / (T : Rat)

theorem amount_ok {T : Nat} (pos : 0 < T) :
    0 ≤ amount T ∧ amount T ≤ 1 ∧ amount T * T = 1 := by
  have h : 0 < (T : Rat) := Rat.natCast_pos.mpr pos
  have ub : (1 : Rat) ≤ T := Rat.natCast_le_natCast.mpr (show 1 ≤ T from pos)
  have eq : amount T * T = 1 := Rat.div_mul_cancel (Rat.ne_of_gt h)
  exact ⟨Rat.le_of_mul_le_mul_right (by rw [eq]; grind) h,
    Rat.le_of_mul_le_mul_right (by rw [eq]; grind) h,eq⟩

theorem mean_bill {T : Nat} (pos : 0 < T) (d : V × V → Rat)
    (bs : List (Block V)) (es : List (V × V)) :
    bill Prod.fst (fun e : Key V => residual d bs e.1) es.zipIdx bs (fun _ => amount T) =
      objective d bs T es / (T : Rat) := by
  have h : 0 < (T : Rat) := Rat.natCast_pos.mpr pos
  have eq : (T : Rat) * amount T = 1 := by rw [Rat.mul_comm]; exact (amount_ok pos).2.2
  have scaled := scaled_bill h eq d bs es
  rw [arc_bill]
  have mul : objective d bs T es / (T : Rat) * T = objective d bs T es :=
    Rat.div_mul_cancel (Rat.ne_of_gt h)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h <;> grind

end Orienteering.Discount
