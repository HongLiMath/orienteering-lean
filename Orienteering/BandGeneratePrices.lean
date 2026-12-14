import Orienteering.BandGenerateStart

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

variable [DecidableEq V] {M : V → Bool}

def fullFlags (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : List (V × V)) (bs : List Bool) (l : Rat) :=
  let J := focused I x M
  let A := predicate I bs
  let g := (grow J bs l).out
  let H := arcs (Shared.routeFrom J x (Whole.zoneOf M A) ds h g)
  let b := plan J (J.d x) x y [] 0 [] H
  let raw := (Shared.produce J b g).map (List.map (retract x (mask J (J.d x) [] 0)))
  raw.map (List.map (retract x M))

def innerFlags (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t)
    (h : Nat) (ds : List (V × V)) (bs : List Bool) (l : Rat) :=
  let J := common I (I.d a) x [u,v] t nn
  let B := predicate I bs
  let Z := channel I (I.d a) u v t B
  let g := (grow J bs l).out
  let H := arcs (Shared.routeFrom J x Z ds h g)
  let b := plan I (I.d a) x y [u,v] t [(x,u),(v,y)] H
  (Shared.produce J b g).map (List.map (retract x (mask I (I.d a) [u,v] t)))

theorem fullFlags_eq (I : Instance V) (x y : V) (M : V → Bool) (h : Nat) (ds : Pairs V) :
    fullFlags I x y M h ds (I.vertices.map (mark x y x y ds)) = Shared.full I x y M h ds := by
  funext l
  have eq := grow_eq (focused I x M) (mark x y x y ds) l
  change grow _ (I.vertices.map _) l = _ at eq
  simp only [fullFlags,Shared.full,predicate_eq,eq]

theorem innerFlags_eq (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t)
    (h : Nat) (ds : Pairs V) :
    innerFlags I a x y u v t nn h ds (I.vertices.map (mark x y u v ds)) =
      Shared.interior I a x y u v t nn h ds := by
  funext l
  have eq := grow_eq (common I (I.d a) x [u,v] t nn) (mark x y u v ds) l
  rw [(common_profiles ..).1] at eq
  simp only [innerFlags,Shared.interior,predicate_eq,eq]

end Generate

end Orienteering.Discount.Carve.Band.Boundary
