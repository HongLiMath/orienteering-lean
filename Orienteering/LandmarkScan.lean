import Orienteering.LandmarkAttempt

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


/-- The requests and the comparison paths have the same order.
Only the requests are passed to the scan. -/
inductive Compared (r : Settings V) : Pairs V → Pairs V → Prop where
  | nil : Compared r [] []
  | add {e es qs ds} : Request r e es → Compared r qs ds →
      Compared r (e::qs) (es++ds)

def keep (I : Instance V) (r : Settings V) (cheap : Bool)
    (H : Pairs V) (e : V × V) (K : Pairs V) :=
  !cheap || decide (6 * bill I (r.blocks I) H K ≤ metric I e)

def scan (I : Instance V) (r : Settings V) (cheap : Bool) (H : Pairs V) :
    Pairs V → List (Trip V)
  | [] => []
  | e::qs =>
    let path := trial I r H e
    if keep I r cheap H e path then
      ⟨e.1,e.2,path⟩ :: scan I r cheap (H++path) qs
    else scan I r cheap H qs

def served (ts : List (Trip V)) := ts.map fun q => (q.src,q.dst)

def ValidTrips (Z : Zone V) (ts : List (Trip V)) :=
  ∀ q ∈ ts, Trail q.src q.dst q.arcs ∧ Z.Legal q.arcs

structure RoutesKept (I : Instance V) (r : Settings V) (cheap : Bool)
    (qs : Pairs V) (ts : List (Trip V)) : Prop where
  good : ValidTrips r.zone ts
  order : (served ts).Sublist qs
  full : cheap = false → served ts = qs
  size : (arcs ts).length ≤ qs.length * lengthBound I.vertices.length r.count r.precision

include ok in
theorem scan_routes (cmp : Compared r qs ds) (cheap : Bool) (H : Pairs V) :
    RoutesKept I r cheap qs (scan I r cheap H qs) := by
  induction cmp generalizing H with
  | nil => exact ⟨by simp [ValidTrips,scan],.slnil,fun _ => rfl,Nat.zero_le _⟩
  | @add e es qs ds req tail ih =>
    let K := trial I r H e
    have p := attempt ok req H
    have len : K.length ≤ lengthBound I.vertices.length r.count r.precision := p.size
    rw [scan]
    split
    · have u := ih (H++K)
      refine ⟨?_,u.order.cons₂ _,?_,?_⟩
      · intro trip m
        rcases List.mem_cons.mp m with rfl | rest
        · exact ⟨p.path,p.legal⟩
        exact u.good trip rest
      · intro h
        exact congrArg (List.cons e) (u.full h)
      change (K++arcs (scan I r cheap (H++K) qs)).length ≤ _
      rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add u.size len
    next no =>
      have u := ih H
      refine ⟨u.good,u.order.cons _,?_,?_⟩
      · intro h
        simp [keep,h] at no
      rw [List.length_cons,Nat.succ_mul]
      exact Nat.le_trans u.size (Nat.le_add_right _ _)

omit [DecidableEq V] in
theorem served_length (I : Instance V) (h : ValidTrips Z ts) :
    total (metric I) (served ts) ≤ total (metric I) (arcs ts) := by
  induction ts with
  | nil => exact Rat.le_refl
  | cons q ts ih =>
    have u := Loops.shortcut I (h q (.head _)).1
    have k := ih (fun t m => h t (.tail _ m))
    change I.d q.src q.dst + total (metric I) (served ts) ≤ total (metric I) (q.arcs++arcs ts)
    rw [total_append]
    grind

end Orienteering.Discount.Landmark
