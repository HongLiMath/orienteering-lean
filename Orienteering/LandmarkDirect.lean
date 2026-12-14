import Orienteering.LandmarkRepair

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}


def direct (I : Instance V) (r : Settings V) (qs : Pairs V) :=
  total (metric I) qs + (qs.length:Rat)*r.error I

omit [DecidableEq V] in
theorem direct_split (I : Instance V) (r : Settings V) (d : Divide qs es ds) :
    direct I r es + direct I r ds = direct I r qs := by
  have a := d.perm.length_eq
  rw [List.length_append] at a
  have h := perm_total d.perm (metric I)
  rw [total_append] at h
  unfold direct
  rw [← a,← h,Rat.natCast_add]; grind

omit [DecidableEq V] in
include ok in
theorem error_nn : 0 ≤ r.error I := by
  have pp := Rat.natCast_pos.mpr ok.pp
  apply Rat.le_of_mul_le_mul_right _ pp
  rw [Settings.error,Rat.div_mul_cancel (Rat.ne_of_gt pp),Rat.zero_mul]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_trans (I.nonneg x x) (ok.bound x))

omit [DecidableEq V] in
include ok in
theorem direct_nonneg (qs : Pairs V) :
    0 ≤ direct I r qs := by
  have h : 0 ≤ total (metric I) qs := by
    induction qs with
    | nil => exact Rat.le_refl
    | cons e es ih => exact Rat.add_nonneg (I.nonneg _ _) ih
  exact Rat.add_nonneg h (Rat.mul_nonneg Rat.natCast_nonneg (error_nn ok))

omit [DecidableEq V] in
theorem cost_upper (I : Instance V) (bs : List (Block V)) (ds : Pairs V) :
    objective (metric I) bs 1 ds ≤ total (metric I) ds := by
  have pos : 0 ≤ total (fun b => cap b ds) bs := by
    induction bs with
    | nil => exact Rat.le_refl
    | cons b bs ih => exact Rat.add_nonneg (cap_range b ds).1 ih
  change total (metric I) ds - total (fun b => cap b ds) bs ≤ _
  grind

include ok in
theorem scan_direct (cnt : 1 ≤ r.count) (cmp : Compared r qs ds)
    (legal : r.zone.Legal qs) (cheap : Bool) (H : Pairs V) :
    bill I (r.blocks I) H (arcs (scan I r cheap H qs)) ≤ direct I r qs := by
  have err := error_nn ok
  induction cmp generalizing H with
  | nil =>
    change bill I _ H [] ≤ direct I r []
    simp only [bill,zero_earned,direct,total,List.length_nil]; grind
  | @add e es qs ds req tail ih =>
    have step := legal e (.head _)
    have one : Request r e [e] :=
      ⟨req.pins,.cons (.nil _),cnt,fun _ m => by simpa [List.mem_singleton.mp m] using step⟩
    have upper := (attempt ok one H).upper
    have d := cost_upper I (available (r.blocks I) H) [e]
    have h : r.zone.Legal qs := fun e m => legal e (.tail _ m)
    have cons : direct I r (e::qs) = metric I e + r.error I + direct I r qs := by
      rw [direct,direct,total,List.length_cons,Rat.natCast_add]; grind
    rw [scan,cons]
    split
    · let K := trial I r H e
      change bill I _ H (K ++ arcs (scan I r cheap (H++K) qs)) ≤ _
      rw [bill_sum]
      have u := ih h (H++K)
      rw [total,total] at d
      grind
    have u := ih h H
    have n : 0 ≤ metric I e := I.nonneg _ _
    grind

end Orienteering.Discount.Landmark
