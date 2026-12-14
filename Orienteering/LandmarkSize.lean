import Orienteering.LandmarkDirect

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}


omit [DecidableEq V] in
theorem row_legal (row : Row Z pins u v qs) : Z.Legal qs := by
  have sides : ∀ {a b : V} {es : Pairs V}, Trail a b es → Z.allowed b →
      Starts Z pins es → Z.Legal es := by
    intro a b es p last start
    induction p with
    | nil => simp [Zone.Legal]
    | @cons d a b es p ih =>
      have h : Z.allowed d := by
        cases p with
        | nil => exact last
        | cons => exact (start _ (.tail _ (.head _))).2
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · exact Bool.and_eq_true_iff.mpr ⟨(start _ (.head _)).2,h⟩
      exact ih last (fun e m => start e (.tail _ m)) e m
  exact sides row.path row.right row.starts

def capSize (I : Instance V) (r : Settings V) (qs : Pairs V) :=
  qs.length * lengthBound I.vertices.length r.count r.precision

structure Bounded (I : Instance V) [DecidableEq V] (r : Settings V)
    (pins : List V) (u v : V) (qs : Pairs V) (ts : List (Trip V)) : Prop where
  rings : Rings r.zone pins ts
  count : ts.length ≤ qs.length+1
  size : (arcs ts).length ≤ 2*capSize I r qs + 1
  length : total (metric I) (arcs ts) ≤
    profit I (r.blocks I) (arcs ts) + 4*direct I r qs + 2*I.d u v

omit [DecidableEq V] in
theorem extend_bill (I : Instance V) (bs : List (Block V)) (H K : Pairs V)
    {B C : Rat} (h : bill I bs [] H ≤ B) (k : bill I bs H K ≤ C) :
    total (metric I) H + total (metric I) K ≤
      profit I bs H - expense I bs H K + 2*B + 2*C := by
  have u := bill_sum I bs [] H K
  rw [List.nil_append] at u
  rw [← profit_add,bill_profit,total_append]
  grind

structure Pass (I : Instance V) [DecidableEq V] (r : Settings V) (qs H : Pairs V)
    (ts : List (Trip V)) : Prop where
  good : ValidTrips r.zone ts
  size : (arcs ts).length ≤ capSize I r qs
  cost : bill I (r.blocks I) H (arcs ts) ≤ direct I r qs

include ok in
theorem subpass (cnt : 1 ≤ r.count) (row : Row r.zone pins u v qs)
    (cmp : Compared r es ds) (sub : es ⊆ qs) (cnt' : es.length ≤ qs.length)
    (pay : direct I r es ≤ direct I r qs) (cheap : Bool) (H : Pairs V) :
    Pass I r qs H (scan I r cheap H es) := by
  have h := scan_routes ok cmp cheap H
  have cost := scan_direct ok cnt cmp (fun e m => row_legal row e (sub m)) cheap H
  exact ⟨h.good,Nat.le_trans h.size (Nat.mul_le_mul_right _ cnt'),Rat.le_trans cost pay⟩

end Orienteering.Discount.Landmark
