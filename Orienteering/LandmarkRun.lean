import Orienteering.LandmarkLedger

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}


abbrev Result (V : Type) := List (Trip V) × List (Trip V)

def execute (I : Instance V) (r : Settings V) (u v : V) (ys : List V) : Result V × Nat :=
  let s := mark r (route u v ys)
  let qs := requests u v ys
  let log := ledger I s true [] qs
  let ts := hits log
  let H := arcs ts
  let l := ledger I s false H (served ts)
  let a := ledger I s false H (misses log)
  let all := ledger I s false [] qs
  let first := paired ts (hits l)
  let other := tour u v (insertTrips log (hits a))
  let out := (choose I (s.blocks I) first other,tour u v (hits all))
  (out,log.length + (l.length + a.length) + all.length)

theorem execute_spec (I : Instance V) (r : Settings V) (u v : V) (ys : List V) :
    execute I r u v ys = (build I r u v ys,3*(ys.length+1)) := by
  have eq := (division I (mark r (route u v ys)) [] (requests u v ys)).perm.length_eq
  rw [List.length_append,req_count] at eq
  simp only [execute,count_ledger,recover_hits,recover_misses,recover_blend,req_count,eq]
  rw [show ys.length+1+(ys.length+1)+(ys.length+1) = 3*(ys.length+1) by omega]
  rfl

def allowed (r : Settings V) (u v : V) (ys : List V) :=
  decide (ys.length + 1 ≤ r.count) && (route u v ys).all r.zone.allowed

def guesses (I : Instance V) (r : Settings V) (u v : V) (k : Nat) :=
  (Refine.landmarks I k).filter (allowed r u v)

def solve (I : Instance V) (r : Settings V) (u v : V) (k : Nat) :=
  (guesses I r u v k).map fun ys => (ys,execute I r u v ys)

include ok in
theorem solution (heavy : Refine.Heavy I k t u (xs++[v])) (size : xs.length+1 ≤ r.count)
    (inside : ∀ w ∈ route u v xs, r.zone.allowed w) :
    ∃ ys out, (ys,out,3*(ys.length+1)) ∈ solve I r u v k ∧ ys.Sublist xs ∧
      (k:Rat)*t ≤ total (metric I) (requests u v ys) ∧
      Built I (mark r (route u v ys)) u v xs ys out := by
  obtain ⟨ys,m,sub,dist,h⟩ := heavy_build ok heavy size inside
  refine ⟨ys,_,List.mem_map.mpr ⟨ys,List.mem_filter.mpr ⟨m,?_⟩,?_⟩,sub,dist,h⟩
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (Nat.le_trans (Nat.succ_le_succ sub.length_le) size),
      List.all_eq_true.mpr fun w j => inside w (((sub.append (.refl [v])).cons₂ u).subset j)⟩
  rw [execute_spec]

end Orienteering.Discount.Landmark
