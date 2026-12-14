import Orienteering.LandmarkSize

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}


theorem fit_pair (row : Row r.zone pins u v qs) (sub : (served ts).Sublist qs)
    (l : Pass I r qs [] ts) (a : Pass I r qs (arcs ts) us)
    (same : served ts = served us) :
    Bounded I r pins u v qs (paired ts us) := by
  have routes := paired_rings same l.good a.good (fun e m => row.starts _ (sub.subset m))
  have h := paired_cost I (r.blocks I) same
  refine ⟨routes,?_,?_,?_⟩
  · have n : ts.length ≤ qs.length := by simpa [served] using sub.length_le
    exact Nat.le_trans (paired_count _ _) (Nat.le.step n)
  · rw [h.2]
    have := l.size
    have := a.size
    omega
  have len := perm_total (paired_perm same) (metric I)
  rw [total_append,backwards_length] at len
  have pay := extend_bill I _ _ _ l.cost a.cost
  have hi := h.1
  have nn := I.nonneg u v
  grind

theorem fit_tour (row : Row r.zone pins u v qs) (l : Pass I r qs [] ts)
    (a : Pass I r qs (arcs ts) us) (same : served vs = qs)
    (good : ValidTrips r.zone vs) (perm : (arcs vs).Perm (arcs ts ++ arcs us)) :
    Bounded I r pins u v qs (tour u v vs) := by
  have h := tour_cost I (r.blocks I) u v perm
  refine ⟨(tour_spec row same good).1,Nat.succ_le_succ (Nat.zero_le _),?_,?_⟩
  · rw [h.2]
    have := l.size
    have := a.size
    omega
  have len := return_length I u v vs
  rw [perm_total perm,total_append] at len
  have pay := extend_bill I _ _ _ l.cost a.cost
  have hi := h.1
  grind

def fullTour (I : Instance V) (r : Settings V) (u v : V) (qs : Pairs V) :=
  tour u v (scan I r false [] qs)

include ok in
theorem full_spec (row : Row r.zone pins u v qs) (cmp : Compared r qs ds) (cnt : 1 ≤ r.count) :
    let ts := fullTour I r u v qs
    Bounded I r pins u v qs ts ∧ ts.length = 1 ∧
      (∀ w ∈ pins, onPath (arcs ts) w) ∧
      -slack I r [] qs ds - I.d u v ≤ profit I (r.blocks I) (arcs ts) := by
  have pass := subpass ok cnt row cmp (fun _ m => m) (Nat.le_refl _) Rat.le_refl false []
  have all := scan_all ok cmp []
  have cover := tour_spec row all.1 pass.good
  have empty : Pass I r qs [] [] := by
    refine ⟨by simp [ValidTrips],Nat.zero_le _,?_⟩
    change bill _ _ _ [] ≤ _
    rw [bill,total,zero_earned]; have := direct_nonneg ok qs; grind
  refine ⟨fit_tour row empty pass all.1 pass.good (List.Perm.refl _),rfl,cover.2,?_⟩
  unfold fullTour
  rw [tour_arcs]
  apply Rat.le_trans _ (closing _ _ _ _)
  have h := all.2
  rw [no_use] at h
  rw [profit]
  change _ ≤ _ - I.d v u
  rw [I.symm v u]
  grind

end Orienteering.Discount.Landmark
