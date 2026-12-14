import Orienteering.BandMeterRun
import Orienteering.BandWholeRecord

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Shared
open Refine Poly
variable {M : V → Bool} {m : Nat}

/-- Supply the same growth record to the discount pool, the spanning
tree of the flow routine, the ordinary forest and all deletion rules. -/
def routeFrom (J : Instance V) (x : V) (Z : Zone V) (ds : List (V × V)) (h : Nat)
    (g : Growth.Record V) :=
  let bs := Zone.pool J Z g.periods ds
  let n := J.vertices.length
  let L := Zone.limit ds.length n h (cap J x) bs
  let tree : Wood V := ⟨g.last.rep,Growth.edges g⟩
  pairPaths (Discount.flow J tree (Zone.charged J Z L) bs ds n h) ds

def produce (J : Instance V) (b : Growth.Completion.Plan V) (g : Growth.Record V) :=
  let us := Growth.Completion.keep J b.H g.periods
  let w := b.choose J us (real J b.H g.periods us)
  w :: (rules b.H g.periods).flatMap (Boundary.candidates J b g.periods g.last)

def full (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : List (V × V)) (l : Rat) :=
  let J := focused I x M
  let A := mark x y x y ds
  let g := (Meter.evaluate J A l).out
  let H := arcs (routeFrom J x (Whole.zoneOf M A) ds h g)
  let b := plan J (J.d x) x y [] 0 [] H
  let raw := (produce J b g).map (List.map (retract x (mask J (J.d x) [] 0)))
  raw.map (List.map (retract x M))

def interior (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t)
    (h : Nat) (ds : List (V × V)) (l : Rat) :=
  let J := common I (I.d a) x [u,v] t nn
  let B := mark x y u v ds
  let Z := channel I (I.d a) u v t B
  let g := (Meter.evaluate J B l).out
  let H := arcs (routeFrom J x Z ds h g)
  let b := plan I (I.d a) x y [u,v] t [(x,u),(v,y)] H
  (produce J b g).map (List.map (retract x (mask I (I.d a) [u,v] t)))

theorem from_eq (J : Instance V) (x : V) (A : V → Bool) (Z : Zone V)
    (ds : List (V × V)) (h : Nat) (l : Rat) :
    routeFrom J x Z ds h (Growth.run J A l) = solve J x A l Z ds h := rfl

theorem full_eq (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : List (V × V)) (l : Rat) :
    full I x y M h ds l = Whole.atPrice I x y M h ds l := by
  simp only [full,Meter.evaluate_eq,from_eq]
  rfl

theorem interior_eq (I : Instance V) (a x y u v : V) (nn : 0 ≤ t)
    (h : Nat) (ds : List (V × V)) (l : Rat) :
    interior I a x y u v t nn h ds l = atRate I a x y u v t nn h ds l := by
  simp only [interior,Meter.evaluate_eq,from_eq]
  rfl

end Shared

end Orienteering.Discount.Carve.Band.Boundary
