import Orienteering.BandShared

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

def pricesFor (J : Instance V) (x : V) (B : V → Bool) (Z : Zone V)
    (ds : List (V × V)) (m : Nat) (f : Rat → List (List V)) :=
  if ds.all Z.inside then (rates J B x m).flatMap f else []

def mainTable (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  let m := ticks I.vertices.length
  let M := Whole.disk I x (beta R)
  let J := focused I x M
  ((demands I x y k).flatMap fun ds =>
    let B := mark x y x y ds
    pricesFor J x B (Whole.zoneOf M B) ds m (full I x y M (m+1) ds)).map (tidy x y)

def innerTable (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  if pos : 0 < R then
    let t := beta R
    let nn := (beta_small pos).1
    let m := ticks I.vertices.length
    ((pairsOf I.vertices I.vertices).flatMap fun e =>
      let J := common I (I.d a) x [e.1,e.2] t nn
      (demands I e.1 e.2 k).flatMap fun ds =>
        let B := mark x y e.1 e.2 ds
        pricesFor J x B (channel I (I.d a) e.1 e.2 t B) ds m
          (interior I a x y e.1 e.2 t nn (m+1) ds)).map (tidy x y)
  else []

def combined (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  mainTable I x y R k ++ innerTable I a R x y k

theorem combined_eq (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    combined I a R x y k = Whole.schedule I a R x y k := by
  have eq1 : full (V:=V) = Whole.atPrice := by
    funext I x y M h ds l
    exact full_eq ..
  have eq2 : interior (V:=V) = atRate := by
    funext I a x y u v t nn h ds l
    exact interior_eq ..
  rw [combined,Whole.schedule]
  unfold mainTable innerTable
  rw [eq1,eq2]
  rfl

/-- This sum counts the tests in the multiplier search and the work
of the shared growth record for each price. It does not charge the
succeeding flow, deletion and reconstruction algorithms. -/
def chargeAt (J : Instance V) (x : V) (B : V → Bool) (Z : Zone V)
    (ds : List (V × V)) (m : Nat) :=
  if ds.all Z.inside then
    let D := cap J x
    let η := D / ((m+1:Nat):Rat)
    Param.workAt J B (top D [job J B]) η (m+1) +
      Param.visits (fun l => (Meter.evaluate J B l).work) (rates J B x m)
  else 0

def rateBound (n : Nat) :=
  let w := n+(ticks n+1)
  (w+1)*(testCount w*switchBound w) + Precision.limitCount n (ticks n+1)*Meter.limit n

theorem charge_bound (J : Instance V) (x : V) (B : V → Bool) (Z : Zone V)
    (ds : List (V × V)) :
    chargeAt J x B Z ds (ticks J.vertices.length) ≤ rateBound J.vertices.length := by
  let n := J.vertices.length
  let m := ticks n
  unfold chargeAt
  split
  · apply Nat.add_le_add (Param.workAt_bound
      (Nat.le_add_right n (m+1)) (Nat.le_add_left (m+1) n) B _ _)
    have len : (rates J B x m).length ≤ Precision.limitCount n (m+1) := by
      apply Precision.limit_count
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ len)
    exact fun l ml => Meter.evaluate_bound J B (nonneg_rates J B x ml)
  exact Nat.zero_le _

theorem rate_poly : Poly rateBound := by
  have m := ticks_poly.plus (constant 1)
  have w := input.plus m
  exact ((w.plus (constant 1)).times ((composed test_poly w).times (composed switch_poly w))).plus
    ((Precision.limit_poly m).times Meter.limit_poly)

end Shared

end Orienteering.Discount.Carve.Band.Boundary
