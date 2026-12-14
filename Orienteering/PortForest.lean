import Orienteering.PortCycle

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

omit [DecidableEq E] in
theorem whole_net (ends : E → V × V) (h : ∀ e ∈ es, Whole (w e)) (x : V) :
    Whole (net ends es w x) := Whole.total fun e m => (h e m).mul (integral_incidence _ _)

omit [DecidableEq E] in
theorem whole_contracted (ne : (ends a).1 ≠ (ends a).2)
    (bal : ∀ x, Whole (net ends (a :: es) w x)) (x : V) :
    Whole (net (contract ends (ends a).1 (ends a).2) es w x) := by
  have eq : net (contract ends (ends a).1 (ends a).2) es w x =
      net (contract ends (ends a).1 (ends a).2) (a :: es) w x := by
    rw [net,net,total]
    have z : divergence x (contract ends (ends a).1 (ends a).2 a) = 0 := by
      simp only [divergence,contract,identify]
      grind
    rw [z]; grind
  rw [eq,contract_net _ _ _ ne]
  split
  · exact Whole.zero
  split
  · exact (bal _).add (bal _)
  exact bal _

theorem cycle_complete (miss : cycle ends es = none)
    (bal : ∀ x, Whole (net ends es w x)) : ∀ e ∈ es, Whole (w e) := by
  induction es generalizing ends with
  | nil => simp
  | cons a es ih =>
    rw [cycle] at miss
    split at miss
    · contradiction
    next ne =>
      have rest := ih (Option.map_eq_none_iff.mp miss) (whole_contracted ne bal)
      rw [List.forall_mem_cons]
      refine ⟨?_,rest⟩
      have sub := (whole_net ends rest (ends a).2).sub (bal (ends a).2)
      have eq : net ends es w (ends a).2 - net ends (a :: es) w (ends a).2 = w a := by
        simp only [net,total,divergence,ne]; grind
      rwa [eq] at sub

end Orienteering.Discount
