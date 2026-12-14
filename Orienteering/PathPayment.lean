import Orienteering.TrimTrail

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


variable {ts : List (Trip V)}
omit [DecidableEq V]

theorem sublist_price {U : Type} {xs ys : List U} (sub : xs.Sublist ys) (g : U → Rat)
    (pos : ∀ e, 0 ≤ g e) : total g xs ≤ total g ys := by
  induction sub with
  | slnil => exact Rat.le_refl
  | cons e _ ih => rw [total]; have := pos e; grind
  | cons₂ e _ ih => rw [total,total]; grind

theorem path_price {used left ps : List (V × V)}
    (sub : ps.Sublist used) (part : (used ++ left).Perm es)
    (g : V × V → Rat) (pos : ∀ e, 0 ≤ g e) : total g ps ≤ total g es := by
  rw [← perm_total part,total_append]
  have := total_nonneg left (f := g) (fun e _ => pos e)
  have := sublist_price sub g pos
  grind

theorem penalty_mono (b : Block V) {x y : Rat} (le : x ≤ y) :
    penalty b x ≤ penalty b y := by
  by_cases m : x ≤ 2
  · rw [show penalty b x = 0 from if_pos m]
    exact penalty_nonneg _ _
  unfold penalty
  rw [if_neg m,if_neg (show ¬y ≤ 2 by grind)]
  exact Rat.mul_le_mul_of_nonneg_left (by grind) b.pos

theorem path_objective {used left ps : List (V × V)}
    (sub : ps.Sublist used) (part : (used ++ left).Perm es)
    (pos : ∀ e, 0 ≤ residual d bs e) :
    objective d bs 1 ps ≤ objective d bs 1 es := by
  rw [← due_eq,← due_eq,due,due]
  have base := path_price sub part _ pos
  have other : total (fun b => penalty b (load b ps)) bs ≤
      total (fun b => penalty b (load b es)) bs := by
    apply Prune.Path.compare_sum
    intro b _
    exact penalty_mono _ (path_price sub part _ (fun e => by unfold crosses; split <;> grind))
  grind

def touches (b : Block V) (es : List (V × V)) := es.any (fun e => b.mask e.1 || b.mask e.2)

theorem Trail.load_lower (p : Trail x y es) (b : Block V) :
    bit (b.mask x) ≤ load b es + bit (b.mask y) ∧
    (touches b es → 2 ≤ bit (b.mask x) + load b es + bit (b.mask y)) := by
  induction p with
  | nil => simp only [touches,List.any_nil,load,total]; grind
  | @cons v x y es path ih =>
    change bit (b.mask x) ≤ crosses b (x,v) + load b es + bit (b.mask y) ∧
      (touches b ((x,v)::es) → 2 ≤ bit (b.mask x) + (crosses b (x,v) + load b es) + bit (b.mask y))
    cases l : b.mask x <;> cases r : b.mask v <;>
      simp [crosses,touches,bit,l,r] at ih ⊢ <;> grind

theorem miss_load (h : ¬ touches b es) : load b es = 0 := by
  rw [← Prune.sum_zero es]
  apply congr_total
  intro e m
  have no : ¬ (b.mask e.1 || b.mask e.2) = true :=
    fun k => h (List.any_eq_true.mpr ⟨e,m,k⟩)
  unfold crosses; grind

end Orienteering.Discount
