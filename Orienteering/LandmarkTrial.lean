import Orienteering.LandmarkBill

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

structure Settings (V : Type) where
  fixed : V → Bool
  price : Rat
  radius : Rat
  zone : Zone V
  count : Nat
  precision : Nat

variable {r : Settings V}

def Settings.blocks (r : Settings V) (I : Instance V) :=
  table I r.zone (run I r.fixed r.price).periods

def Settings.error (r : Settings V) (I : Instance V) :=
  (I.vertices.length:Rat)*r.radius/(r.precision:Rat)

def trial (I : Instance V) (r : Settings V) (H : Pairs V) (e : V × V) :=
  arcs (Zone.route I r.fixed r.price r.radius (reduce r.zone H) [e] r.count r.precision)

def bill (I : Instance V) (bs : List (Block V)) (H K : Pairs V) :=
  total (metric I) K - earned (available bs H) K

structure Valid (I : Instance V) (r : Settings V) (x : V) : Prop where
  fixed : r.fixed x
  pos : 0 ≤ r.price
  bound : ∀ y, I.d x y ≤ r.radius
  pp : 0 < r.precision

structure Request (r : Settings V) (e : V × V) (es : Pairs V) : Prop where
  pins : Terminals r.zone e
  path : Trail e.1 e.2 es
  size : es.length ≤ r.count
  legal : r.zone.Legal es

omit [DecidableEq V] in
theorem single_request (req : Request r e es) : Routes r.count [e] es := by
  simpa using Routes.cons req.path req.size (.nil : Routes _ [] [])

omit [DecidableEq V] in
theorem single_trip (h : Paired [e] ts) : Trail e.1 e.2 (arcs ts) := by
  have src := h.froms
  have dst := h.tos
  cases ts with
  | nil => simp at src
  | cons q qs =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,List.map_eq_nil_iff] at src
    obtain ⟨u,rfl⟩ := src
    have v : q.dst = e.2 := List.mem_singleton.mp (dst.subset (.head _))
    rw [← u,← v]
    simpa [arcs] using (h.paths q (.head _)).1

omit [DecidableEq V] in
theorem empty_cost (I : Instance V) (bs : List (Block V)) : objective (metric I) bs 1 [] = 0 := by
  have all : total (fun b : Block V => cap b []) bs = 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [total,ih]
      simp only [cap,load,total]
      split <;> grind
  change 0 - total (fun b => cap b []) bs = 0
  rw [all]; grind

omit [DecidableEq V] in
theorem nonnegative (pos : ∀ e, 0 ≤ residual (metric I) bs e) (ds : Pairs V) :
    0 ≤ objective (metric I) bs 1 ds := by
  rw [← empty_cost I bs]
  exact path_objective (List.nil_sublist ds) (by simp : (ds++[]).Perm ds) pos

theorem allowance (ok : Valid I r x) (H : Pairs V) (e : V × V) :
    let fs := (run I r.fixed r.price).periods
    let bs := Zone.pool I (reduce r.zone H) fs [e]
    total Block.weight bs / (r.precision:Rat) ≤ r.error I := by
  intro fs bs
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr ok.pp)
  rw [Settings.error,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ok.pp)),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ok.pp))]
  exact Rat.le_trans (skip_nonneg _ _ (fun b _ => b.pos))
    (eligible_bounds (record I r.fixed ok.pos).1 ok.fixed ok.bound [e]).2

end Orienteering.Discount.Landmark
