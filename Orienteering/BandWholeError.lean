import Orienteering.BandWholeTable
import Orienteering.BandAcross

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

omit [DecidableEq V] in
theorem radius (I : Instance V) (x : V) (nn : 0 ≤ t) :
    let J := focused I x (disk I x t)
    ∀ z, J.d x z ≤ envelope I t := by
  have b : 0 ≤ envelope I t := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  exact focused_ball I x _ b (fun _ h => of_decide_eq_true h)

private theorem eighth {d : Rat} (le : 8*d ≤ ((n+1:Nat):Rat)*t) :
    d/((n+1:Nat):Rat) ≤ t/8 := by
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos n)
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have eq : t/8*8 = t := Rat.div_mul_cancel (by decide)
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat) < 8)
  rw [Rat.mul_comm d, Rat.mul_comm (t/8),Rat.mul_assoc,eq]
  exact le

omit [DecidableEq V] in
theorem grid (I : Instance V) (x : V) (nn : 0 ≤ t) :
    let J := focused I x (disk I x t)
    (J.vertices.length:Rat) * mesh J x (ticks I.vertices.length) ≤ t/8 := by
  intro J
  have bd := radius I x nn
  have h : cap J x ≤ envelope I t := peak_le _ _ (Rat.le_trans (J.nonneg x x) (bd x)) bd
  have tight := enough_ticks I nn
  have le : 8*((I.vertices.length:Rat)*cap J x) ≤ ((ticks I.vertices.length+1:Nat):Rat)*t :=
    by
      have prod := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=I.vertices.length))
      grind
  have eq : J.vertices = I.vertices := rfl
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos (ticks I.vertices.length))
  rw [eq]
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.mul_assoc,mesh,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have r := Rat.mul_le_mul_of_nonneg_right (eighth le) (Rat.le_of_lt pos)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at r
  exact r

theorem error (I : Instance V) (nn : 0 ≤ t) (fixed : A x) (pos : 0 ≤ lam)
    (Z : Zone V) (ds : List (V × V)) :
    let J := focused I x (disk I x t)
    let bs := Zone.pool J Z (Growth.run J A lam).periods ds
    total Discount.Block.weight bs / ((ticks I.vertices.length+1:Nat):Rat) ≤ t/8 := by
  intro J bs
  have hist := (record J A pos).1
  have ub := (eligible_bounds hist fixed (radius I x nn) ds).2
  have tight := enough_ticks I nn
  have skip := skip_nonneg (xs:=eligible (Growth.run J A lam).periods ds)
    (Zone.acceptsBlock J Z) Discount.Block.weight (fun b _ => b.pos)
  have w : total Discount.Block.weight bs ≤ (I.vertices.length:Rat)*envelope I t := Rat.le_trans skip ub
  apply eighth
  grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
