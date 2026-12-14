import Orienteering.BandAttached

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

/-- The discount in the flow objective can be collected by the
completion forest. Its anchor list is known before solving the flow. -/
theorem redeem (hist : History J (mark x y u v ds) lam fs s) (I : Instance V)
    (p : V → Rat) (t : Rat) (ts : List (Trip V)) :
    let Z := channel I p u v t (mark x y u v ds)
    rebate (Zone.pool J Z fs ds) ts ≤ 2*prices fs (unit (arcs ts) (ds.map Prod.fst)) := by
  intro Z
  let j : Group V := ⟨Z,ds⟩
  have sep : Batch.Disjoint [j] := by simp [Batch.Disjoint]
  have skip : ∀ b ∈ [j], ∀ w ∈ ds.map Prod.fst, ¬ b.zone.vet w := by
    intro b m w mw
    rw [List.mem_singleton.mp m]
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mw
    have paid : mark x y u v ds e.1 := Bool.or_eq_true _ _ |>.mpr
      (.inr (List.any_eq_true.mpr ⟨e,me,decide_eq_true (.inl rfl)⟩))
    simp only [j,Z,channel,paid,Bool.not_true]
    decide
  have le := Growth.Completion.Restricted.Series.collect hist sep skip (arcs ts)
  rw [total,total,Rat.add_zero] at le
  exact le

theorem change_eq (nu : u ≠ y) (nv : v ≠ x) (I J : Instance V) (p : V → Rat)
    (t : Rat) (es : List (V × V)) :
    let b := plan I p x y [u,v] t [(x,u),(v,y)] es
    b.change J (p v - p u) (feeL x t) (feeR y t) =
      total (metric J) es + (p v - p u) + 1010*t := by
  intro b
  simp only [b,Growth.Completion.Plan.change,plan,List.map_cons,List.map_nil,
    total,feeL,feeR,slot,if_neg nu,if_neg nv]
  grind

omit [DecidableEq V] in
theorem discount_bill {d a b w u f k e c t : Rat}
    (len : 2*w + u ≤ 2*d) (pay : d-f ≤ e) (re : f ≤ 2*k)
    (le : c ≤ a+b + (d + w + 1010*t) - 4*k) :
    c + u/2 ≤ a + b + 2*e + 1010*t := by
  have := Rat.div_mul_cancel (a:=u) (b:=2) (by decide)
  grind

end Orienteering.Discount.Carve.Band.Boundary
