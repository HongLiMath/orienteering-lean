import Orienteering.BandEntry

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
open Poly Refine
variable {m : Nat}

/-- Count flow iterations, returned arc occurrences, growth events and
walks emitted at the actual multipliers. Invalid rows incur only the
test. These counts do not charge the inside of a flow iteration. -/
def effort (J : Instance V) (x : V) (B : V → Bool) (Z : Zone V)
    (ds : List (V × V)) (h : Nat) (l : Rat) :=
  let g := Growth.run J B l
  let H := arcs (solve J x B l Z ds h)
  iterations ds J.vertices.length h + H.length + g.periods.length

def singleWork (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t)
    (h m : Nat) (ds : List (V × V)) :=
  let J := common I (I.d a) x [u,v] t nn
  let B := mark x y u v ds
  let Z := channel I (I.d a) u v t B
  1 + ds.length + if ds.all Z.inside then
    Param.visits (fun l => 1 + effort J x B Z ds h l +
      (atRate I a x y u v t nn h ds l).length) (rates J B x m)
  else 0

def effortBound (k h n : Nat) :=
  let e := (2*k+1)*(n+1)
  let it := h * (h * ((e+2)*(e+2)))
  it + (it*e + 3*n*n*n) + 3*n

def singleBound (k h m n : Nat) := 1+(2*k+1) +
  Precision.limitCount n (m+1)*(1+effortBound k h n + perPrice n)

theorem effort_le (fixed : A x) (pos : 0 ≤ lam) (acc : 0 < h)
    (legal : Z.Legal ds) (le : ds.length ≤ 2*k+1) :
    effort J x A Z ds h lam ≤ effortBound k h J.vertices.length := by
  have one : 1 ≤ J.vertices.length := List.length_pos_of_mem (J.complete x)
  have cmp := Growth.Completion.Restricted.Series.direct one ds
  have len := (Zone.route_spec J fixed pos (cap_bound J x) acc cmp legal).2.2.2
  have scaled := Nat.mul_le_mul_right (J.vertices.length+1) le
  have w := Nat.add_le_add_right scaled 2
  have it := Nat.mul_le_mul_left h (Nat.mul_le_mul_left h (Nat.mul_le_mul w w))
  exact Nat.add_le_add (Nat.add_le_add it (Nat.le_trans len
    (Nat.add_le_add (Nat.mul_le_mul it scaled) (Nat.le_refl _)))) (Growth.length_bound J A pos)

theorem single_le (a x y : V) (nn : 0 ≤ t) (acc : 0 < h)
    (mem : ds ∈ demands I u v k) :
    singleWork I a x y u v t nn h m ds ≤ singleBound k h m I.vertices.length := by
  let J := common I (I.d a) x [u,v] t nn
  let B := mark x y u v ds
  let Z := channel I (I.d a) u v t B
  have eq : J.vertices = I.vertices := (common_profiles ..).1
  have le := demand_width mem
  unfold singleWork singleBound
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add_left le 1) ?_
  by_cases test : ds.all Z.inside
  · rw [if_pos test]
    have count : (rates J B x m).length ≤ Precision.limitCount I.vertices.length (m+1) := by
      rw [← eq]; apply Precision.limit_count
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ count)
    intro l ml
    have pos := nonneg_rates J B x ml
    have ok : Z.Legal ds := List.all_eq_true.mp test
    have up := effort_le (J:=J) (mark_start x y u v ds) pos acc ok le
    rw [eq] at up
    exact Nat.add_le_add (Nat.add_le_add_left up 1) (atRate_le I a x y u v nn pos h ds)
  rw [if_neg test]
  exact Nat.zero_le _

end Orienteering.Discount.Carve.Band.Boundary
