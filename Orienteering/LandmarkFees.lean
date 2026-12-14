import Orienteering.LandmarkDivide

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


def expense (I : Instance V) (bs : List (Block V)) (H K : Pairs V) :=
  total (metric I) K - 2*earned (available bs H) K

def profit (I : Instance V) (bs : List (Block V)) (H : Pairs V) :=
  2*earned bs H - total (metric I) H

omit [DecidableEq V] in
theorem profit_add (I : Instance V) (bs : List (Block V)) (H K : Pairs V) :
    profit I bs (H++K) = profit I bs H - expense I bs H K := by
  rw [profit,profit,expense,total_append,newly]
  grind

omit [DecidableEq V] in
theorem cost_perm (I : Instance V) (bs : List (Block V)) (perm : es.Perm ds) :
    objective (metric I) bs 1 es = objective (metric I) bs 1 ds := by
  have h (b : Block V) : load b es = load b ds := perm_total perm (crosses b)
  simp only [objective,h,perm_total perm (metric I)]

omit [DecidableEq V] in
theorem split_cost (I : Instance V) (bs : List (Block V)) (es ds : Pairs V) :
    objective (metric I) bs 1 es + objective (metric I) bs 1 ds ≤
      objective (metric I) bs 1 (es++ds) := by
  have h := charge I [] [] es ds bs
  rw [List.append_nil,no_use] at h
  grind

omit [DecidableEq V] in
theorem spent_once (I : Instance V) (bs : List (Block V)) (H ds : Pairs V) :
    objective (metric I) (available bs H) 1 ds ≤ objective (metric I) bs 1 ds + earned bs H := by
  have h := charge I [] H [] ds bs
  simp only [List.nil_append,no_use,zero_earned,empty_cost] at h
  grind

theorem split_slack (I : Instance V) (r : Settings V) (old : Pairs V)
    {q₁ q₂ d₁ d₂ : Pairs V} (divide : Divide qs q₁ q₂) (perm : (d₁++d₂).Perm ds) :
    slack I r old q₁ d₁ + slack I r old q₂ d₂ ≤
      slack I r [] qs ds + earned (r.blocks I) old := by
  let bs := r.blocks I
  have hi := split_cost I (available bs old) d₁ d₂
  rw [cost_perm I _ perm] at hi
  have top := spent_once I bs old ds
  have count := divide.perm.length_eq
  rw [List.length_append] at count
  unfold slack
  rw [no_use,← count,Rat.natCast_add]
  grind

include ok in
theorem both_costs (cmp : Compared r qs ds) (old : Pairs V)
    {q₁ q₂ : Pairs V} (divide : Divide qs q₁ q₂) :
    let bs := r.blocks I
    expense I bs old (arcs (scan I r false old q₁)) +
      expense I bs old (arcs (scan I r false old q₂)) ≤
    slack I r [] qs ds + earned bs old := by
  obtain ⟨as,bs,a,b,perm⟩ := divide.partition cmp
  have l := (scan_all ok a old).2
  have u := (scan_all ok b old).2
  have sum := split_slack I r old divide perm
  dsimp only
  unfold expense
  grind

end Orienteering.Discount.Landmark
