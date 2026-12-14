import Orienteering.LandmarkTrial

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


def lengthBound (N n p : Nat) :=
  iterations [((),())] n p * (1 * (n+1)) + 3*N*N*N

structure Outcome (I : Instance V) [DecidableEq V] (r : Settings V) (H : Pairs V)
    (e : V × V) (es K : Pairs V) : Prop where
  path : Trail e.1 e.2 K
  legal : r.zone.Legal K
  size : K.length ≤ lengthBound I.vertices.length r.count r.precision
  lower : 0 ≤ bill I (r.blocks I) H K
  upper : bill I (r.blocks I) H K ≤
    objective (metric I) (available (r.blocks I) H) 1 es + r.error I

include ok in
theorem attempt (req : Request r e es) (H : Pairs V) :
    Outcome I r H e es (trial I r H e) := by
  let fs := (run I r.fixed r.price).periods
  let z := reduce r.zone H
  let ts := Zone.route I r.fixed r.price r.radius z [e] r.count r.precision
  have eq : Zone.pool I z fs [e] = available (r.blocks I) H := usable I fs req.pins H
  obtain ⟨h,u,a,b⟩ := Zone.route_spec I ok.fixed ok.pos ok.bound ok.pp
    (single_request req) (show z.Legal es from req.legal)
  refine ⟨single_trip h,u,b,?_,?_⟩
  · have low := nonnegative (Zone.positive (record I r.fixed ok.pos).1 z [e]) (arcs ts)
    rw [h.price (Zone.avoid I z fs [e]) (metric I),eq] at low
    exact low
  have le : total Block.weight (Zone.pool I z fs [e]) / (r.precision:Rat) ≤ r.error I :=
    allowance ok H e
  unfold bill
  rw [← eq]
  change total (metric I) (arcs ts) - rebate (Zone.pool I z fs [e]) ts ≤
    objective (metric I) (Zone.pool I z fs [e]) 1 es + r.error I
  grind

omit [DecidableEq V] in
theorem no_use (bs : List (Block V)) : available bs [] = bs := by
  simp [available,touches]

omit [DecidableEq V] in
theorem zero_earned (bs : List (Block V)) : earned bs [] = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [earned,total,touches,Rat.zero_add] at ih ⊢
    exact ih

omit [DecidableEq V] in
theorem one_arc (h : Trail x y es) (I : Instance V) :
    metric I (x,y) ≤ total (metric I) es := Loops.shortcut I h

end Orienteering.Discount.Landmark
