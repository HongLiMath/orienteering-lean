import Orienteering.ZoneCost

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Zone
variable {z : Zone V} {p : Nat} {D M : Rat} {ts : List (Trip V)}


def limit (q n p : Nat) (D : Rat) (bs : List (Block V)) :=
  ((q*n : Nat) : Rat)*(2*D) + total Block.weight bs/(p : Rat) + 1

omit [DecidableEq V]

theorem metric_sum (bound : ∀ y, I.d x y ≤ D) (es : List (V × V)) :
    total (metric I) es ≤ (es.length : Rat)*(2*D) := by
  induction es with
  | nil => change (0 : Rat) ≤ 0 * (2*D); grind
  | cons e es ih =>
    have t := I.triangle e.1 x e.2
    rw [I.symm e.1 x] at t
    have := bound e.1
    have := bound e.2
    rw [List.length_cons,total,Rat.natCast_add]
    unfold metric at *
    grind

theorem upper (bound : ∀ y, I.d x y ≤ D) (bs : List (Block V)) (r : Routes n qs ds) :
    objective (metric I) bs 1 ds ≤ ((qs.length*n : Nat) : Rat)*(2*D) := by
  have dp := Rat.le_trans (I.nonneg x x) (bound x)
  have le := Rat.le_trans (metric_sum bound ds)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr r.size) (by grind))
  unfold objective
  have aux (b : Block V) : 0 ≤ b.weight * (if load b ds ≤ 2*1 then load b ds else 2*1) := by
    apply Rat.mul_nonneg b.pos
    split
    · exact total_nonneg ds (fun e _ => by unfold crosses; split <;> grind)
    grind
  have := total_nonneg bs (fun b _ => aux b)
  grind

theorem limit_pos (q n : Nat) (bs : List (Block V)) (dp : 0 ≤ D) (pp : 0 < p) :
    0 ≤ limit q n p D bs := by
  have pos := Rat.mul_nonneg (show (0 : Rat) ≤ ((q*n : Nat) : Rat) from Rat.natCast_nonneg) (show 0 ≤ 2*D by grind)
  have price := total_nonneg bs (f := Block.weight) (fun b _ => b.pos)
  have h : 0 < (p : Rat) := Rat.natCast_pos.mpr pp
  have cost : 0 ≤ total Block.weight bs/(p : Rat) :=
    Rat.le_of_mul_le_mul_right (by rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]; grind) h
  unfold limit
  grind

theorem remove_fee (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p)
    (pos : ∀ e, 0 ≤ residual (metric I) bs e) (r : Routes n qs ds) (ok : z.Legal ds)
    (low : objective (charged I z (limit qs.length n p D bs)) bs 1 es ≤
      objective (charged I z (limit qs.length n p D bs)) bs 1 ds +
        total Block.weight bs / (p : Rat)) :
    z.Legal es ∧ objective (metric I) bs 1 es ≤
      objective (metric I) bs 1 ds + total Block.weight bs / (p : Rat) := by
  rw [charged_eq _ _ _ ok] at low
  have ub := upper bound bs r
  have free : z.Legal es := inside_of_low pos
    (limit_pos qs.length n bs (Rat.le_trans (I.nonneg x x) (bound x)) pp)
    (by unfold limit at low ⊢; grind)
  rw [charged_eq _ _ _ free] at low
  exact ⟨free,low⟩


end Zone

end Orienteering.Discount
