import Orienteering.LandmarkScan

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


omit [DecidableEq V] in
theorem fresh_sum (bs : List (Block V)) (H K ps : Pairs V) :
    earned (available bs H) (K++ps) =
      earned (available bs H) K + earned (available bs (H++K)) ps := by
  have h := newly bs H (K++ps)
  rw [← List.append_assoc,newly,newly bs H] at h
  grind

omit [DecidableEq V] in
theorem bill_sum (I : Instance V) (bs : List (Block V)) (H K ps : Pairs V) :
    bill I bs H (K++ps) = bill I bs H K + bill I bs (H++K) ps := by
  unfold bill
  rw [total_append,fresh_sum]
  grind

/-- Omitted requests are charged one sixth of their direct distance.
Keeping all requests gives zero for this term. -/
structure Report (I : Instance V) (bs : List (Block V)) (δ : Rat)
    (cheap : Bool) (H qs ds : Pairs V) (ts : List (Trip V)) : Prop where
  low : 0 ≤ bill I bs H (arcs ts)
  inexpensive : cheap = true → 6*bill I bs H (arcs ts) ≤ total (metric I) (arcs ts)
  account :
    6*bill I bs H (arcs ts) + total (metric I) qs - total (metric I) (served ts) ≤
    6*(objective (metric I) (available bs H) 1 ds +
      earned (available bs H) (arcs ts) + (qs.length:Rat)*δ)

variable {cheap : Bool} {δ : Rat}

omit [DecidableEq V] in
theorem carry (low : 0 ≤ bill I bs H K)
    (enough : bill I bs H K ≤ objective (metric I) (available bs H) 1 es + δ)
    (save : cheap = true → 6*bill I bs H K ≤ total (metric I) K)
    (tail : Report I bs δ cheap (H++K) qs ds ts) (e : V × V) :
    Report I bs δ cheap H (e::qs) (es++ds) (⟨e.1,e.2,K⟩::ts) := by
  constructor
  · change 0 ≤ bill I bs H (K++arcs ts)
    rw [bill_sum]
    exact Rat.add_nonneg low tail.low
  · intro h
    change 6*bill I bs H (K++arcs ts) ≤ total (metric I) (K++arcs ts)
    rw [bill_sum,total_append]
    have := tail.inexpensive h
    have := save h
    grind
  have adj := charge I H K es ds bs
  rw [newly bs H K] at adj
  have a := tail.account
  change 6*bill I bs H (K++arcs ts) + total (metric I) (e::qs) - total (metric I) (e::served ts) ≤
    6*(objective (metric I) (available bs H) 1 (es++ds) +
      earned (available bs H) (K++arcs ts) + ((e::qs).length:Rat)*δ)
  rw [bill_sum,total,total,fresh_sum,List.length_cons,Rat.natCast_add]
  grind

omit [DecidableEq V] in
theorem leave (expensive : metric I e < 6*(objective (metric I) (available bs H) 1 es + δ))
    (tail : Report I bs δ cheap H qs ds ts) :
    Report I bs δ cheap H (e::qs) (es++ds) ts := by
  refine ⟨tail.low,tail.inexpensive,?_⟩
  have cost := charge I H [] es ds bs
  rw [List.append_nil] at cost
  have := tail.account
  rw [total,List.length_cons,Rat.natCast_add]
  grind

end Orienteering.Discount.Landmark
