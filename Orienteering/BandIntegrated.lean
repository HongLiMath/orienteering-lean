import Orienteering.BandFlowPick

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

def cap (J : Instance V) (x : V) := Growth.radius J x

omit [DecidableEq V] in
theorem cap_bound (J : Instance V) (x z : V) : J.d x z ≤ cap J x :=
  peak_ge (J.d x) (J.complete z)

def solve (J : Instance V) (x : V) (A : V → Bool) (lam : Rat) (Z : Zone V)
    (ds : List (V × V)) (h : Nat) :=
  Zone.route J A lam (cap J x) Z ds J.vertices.length h

/-- A row takes a demand list, not a flow or a deletion rule. The
admissibility test is applied before running the flow algorithm. -/
def row (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t) (lam : Rat)
    (h : Nat) (ds : List (V × V)) : List (List V) :=
  let A := mark x y u v ds
  let Z := channel I (I.d a) u v t A
  if ds.all Z.inside then
    let J := common I (I.d a) x [u,v] t nn
    let ts := solve J x A lam Z ds h
    menu I (I.d a) x y [u,v] t nn [(x,u),(v,y)] (arcs ts) A lam
  else []

omit [DecidableEq V] in
theorem Interior.demand_legal (d : Interior I a x y u v R t xs ys)
    (nn : 0 ≤ t) (sel : Selection I a R (route u v ys) qs) (A : V → Bool) :
    (requests u v qs).all (channel I (I.d a) u v t A).inside := by
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends u v ys)
  have keep (w : V) (m : w ∈ route u v ys) : (channel I (I.d a) u v t A).allowed w := by
    have b := d.band w m
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨d.contacts.retained (d.sub.sublist.subset m),decide_eq_true ⟨by grind,by grind⟩⟩
  apply List.all_eq_true.mpr
  intro e m
  obtain ⟨f,g⟩ := request_members l r (fun p h => ends_mem (sel.mem p h)) e m
  exact Bool.and_eq_true _ _ |>.mpr ⟨keep _ f,keep _ g⟩

def expense (J : Instance V) (Z : Zone V) (fs : List (Frame V)) (ds : List (V × V))
    (u v : V) (ys : List V) (h : Nat) :=
  let bs := Zone.pool J Z fs ds
  objective (metric J) bs 1 (steps u v ys) + total Discount.Block.weight bs / (h:Rat)

theorem Interior.row_covers (d : Interior I a x y u v R t xs ys)
    (nn : 0 ≤ t) (pos : 0 ≤ lam) (acc : 0 < h) (rp : 0 < R)
    (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route u v ys) qs) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    let H := arcs (solve J x B lam Z ds h)
    let E := expense J Z (Growth.run J B lam).periods ds u v ys h
    Covered I a x y xs J B lam H (Transport.span I qs) (2*E + 1010*t)
      (row I a x y u v t nn lam h ds) := by
  intro J ds B Z H E
  have localLim := sub_limit lim d.sub
  have pieces := sel.simultaneous rp localLim
  have le : (steps u v ys).length ≤ J.vertices.length :=
    Scales.steps_le J (nd.sublist d.sub.sublist)
  obtain ⟨paired,ok,bill,_⟩ :=
    constrained pieces le (d.inside nn B) (mark_start x y u v ds) pos (cap_bound J x) acc
  have test : ds.all Z.inside := d.demand_legal nn sel B
  unfold row
  dsimp only
  rw [if_pos test]
  exact d.apply_flow nn pos localLim sel paired ok E bill

end Orienteering.Discount.Carve.Band.Boundary
