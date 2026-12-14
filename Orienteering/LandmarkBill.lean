import Orienteering.LandmarkPool

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]


def coin (H : Pairs V) (b : Block V) := if touches b H then 2*b.weight else 0

def cap (b : Block V) (ds : Pairs V) :=
  b.weight * (if load b ds ≤ 2*1 then load b ds else 2*1)

def left (H ds : Pairs V) (b : Block V) := if touches b H then 0 else cap b ds

theorem cap_range (b : Block V) (ds : Pairs V) : 0 ≤ cap b ds ∧ cap b ds ≤ 2*b.weight := by
  have h := Batch.load_pos b ds
  unfold cap
  constructor
  · exact Rat.mul_nonneg b.pos (by split <;> grind)
  rw [Rat.mul_comm 2 b.weight]
  exact Rat.mul_le_mul_of_nonneg_left (by split <;> grind) b.pos

theorem cap_append (b : Block V) (es ds : Pairs V) :
    cap b (es++ds) ≤ cap b es + cap b ds := by
  unfold cap
  rw [← Rat.mul_add]
  apply Rat.mul_le_mul_of_nonneg_left _ b.pos
  have eq : load b (es++ds) = load b es + load b ds := total_append ..
  have := Batch.load_pos b es
  have := Batch.load_pos b ds
  split <;> split <;> split <;> grind

theorem touches_append (b : Block V) (H K : Pairs V) :
    touches b (H++K) = (touches b H || touches b K) := by simp [touches]

theorem one_trial (H K es ds : Pairs V) (b : Block V) :
    left H (es++ds) b + coin H b ≤ left H es b + left (H++K) ds b + coin (H++K) b := by
  have := cap_append b es ds
  have := cap_range b ds
  simp only [left,coin,touches_append]
  cases touches b H <;> cases touches b K <;> simp <;> grind

theorem total_available (H es : Pairs V) (bs : List (Block V)) :
    total (fun b => cap b es) (available bs H) = total (left H es) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold available at ih ⊢
    cases h : touches b H <;> simp [h,left,total,ih,Rat.zero_add]

theorem remaining_cost (I : Instance V) (H es : Pairs V) (bs : List (Block V)) :
    objective (metric I) (available bs H) 1 es =
      total (metric I) es - total (left H es) bs := by
  rw [← total_available]; rfl

/-- Compare the current request and the remaining requests. The only
possible loss is the discount newly claimed by the kept path K. -/
theorem charge (I : Instance V) (H K es ds : Pairs V) (bs : List (Block V)) :
    objective (metric I) (available bs H) 1 es +
      objective (metric I) (available bs (H++K)) 1 ds ≤
    objective (metric I) (available bs H) 1 (es++ds) + earned bs (H++K) - earned bs H := by
  have pay : total (left H (es++ds)) bs + earned bs H ≤
      total (left H es) bs + total (left (H++K) ds) bs + earned bs (H++K) := by
    unfold earned
    rw [← Prune.Path.add_sum,← Prune.Path.add_sum,← Prune.Path.add_sum]
    apply Prune.Path.compare_sum
    exact fun b _ => one_trial H K es ds b
  rw [remaining_cost,remaining_cost,remaining_cost,total_append]
  grind

theorem newly (bs : List (Block V)) (H K : Pairs V) :
    earned bs (H++K) = earned bs H + earned (available bs H) K := by
  induction bs with
  | nil => simp [earned,available,total,Rat.zero_add]
  | cons b bs ih =>
    unfold earned available at ih ⊢
    cases h : touches b H <;> cases k : touches b K <;>
      simp [total,h,k,touches_append] at ih ⊢ <;> grind

end Orienteering.Discount.Landmark
