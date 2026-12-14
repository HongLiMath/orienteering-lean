import Orienteering.PortBalance

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E]


omit [DecidableEq V] in
theorem whole_demand (qs : List (V × V)) (m : V → Bool) : Whole (demand qs m) := by
  have z (x : V) : Whole (bit (m x)) := by
    unfold bit
    split
    · exact .one
    exact .zero
  exact Whole.total (fun e _ => (z e.1).sub (z e.2))

theorem plain_constant (top : List (Block V)) (x : V) :
    ConstantOn top (fun y => decide (y = x) && (owner top x).isNone) := by
  intro b m y z my mz
  cases h : owner top x with
  | some => simp
  | none =>
    have no := owner_none.mp h b m
    have dy : y ≠ x := fun e => no (e ▸ my)
    have dz : z ≠ x := fun e => no (e ▸ mz)
    simp [dy,dz]

theorem Balance.integral (bal : Balance ends es top qs w) (flat : Flat top) (I : Instance V)
    (z : Port V) : Whole (net (wiring I top ends) es w z) := by
  obtain ⟨v,io⟩ := z
  cases io with
  | none =>
    rw [ordinary_net,bal.matchDemand _ (plain_constant top v)]
    exact whole_demand ..
  | some io =>
    by_cases rep : ∃ b ∈ top, ∃ x, b.mask x ∧ representative I b x = v
    · obtain ⟨b,m,x,mx,rfl⟩ := rep
      rw [flat.port_net I m mx,bal.unit _ m]
      split
      · exact .one
      exact Whole.zero.sub .one
    have no (x : V) (out : Bool) : tag I top x out ≠ (v,some io) := by
      intro eq
      unfold tag at eq
      cases h : owner top x with
      | none => simp [h] at eq
      | some b =>
        simp only [h,Prod.mk.injEq] at eq
        exact rep ⟨b,List.mem_of_find?_eq_some h,x,owner_mem h,eq.1⟩
    apply Whole.total
    intro e _
    simp only [divergence,wiring,if_neg (no _ _)]
    have eq : w e * (0 - 0) = 0 := by grind
    rw [eq]
    exact .zero

end Orienteering.Discount
