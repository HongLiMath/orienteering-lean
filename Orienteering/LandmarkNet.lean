import Orienteering.LandmarkBins

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)

open Prune.Path (steps steps_split)
variable {r : Settings V} {xs ys zs : List V}

open Grid (pairs)
open Loops (retract focused retract_first)
variable {a : V} {w R low : Rat} {points : List V}


def retain (I : Instance V) (u : V) (w : Rat) (points : List V) (y : V) :=
  decide (104*w < I.d u y) || points.any (fun z => decide (I.d z y ≤ w))

def restrictTo (I : Instance V) (u : V) (w : Rat) (points : List V) :=
  focused I u (retain I u w points)

theorem retain_point (I : Instance V) (u : V) (nn : 0 ≤ w) (m : y ∈ points) :
    retain I u w points y := by
  apply Bool.or_eq_true_iff.mpr
  exact .inr (List.any_eq_true.mpr ⟨y,m,decide_eq_true (by rw [I.diag]; exact nn)⟩)

theorem same_dist (m : retain I u w points x) (n : retain I u w points y) :
    (restrictTo I u w points).d x y = I.d x y := by
  change I.d (retract _ _ _) (retract _ _ _) = _
  simp only [retract,m,n,if_true]

theorem net_all (I : Instance V) (u : V) (nn : 0 ≤ w) (first : u ∈ points) :
    Net (restrictTo I u w points) u w points := by
  intro y close
  by_cases yes : retain I u w points y
  · rw [same_dist (retain_point I u nn first) yes] at close
    have mem := (Bool.or_eq_true_iff.mp yes).resolve_left
      (fun h => Rat.not_lt.mpr close (of_decide_eq_true h))
    obtain ⟨x,m,h⟩ := List.any_eq_true.mp mem
    exact ⟨x,m,by rw [same_dist (retain_point I u nn m) yes]; exact of_decide_eq_true h⟩
  refine ⟨u,first,?_⟩
  change I.d (retract u (retain I u w points) u) (retract u (retain I u w points) y) ≤ _
  rw [retract_first,retract,if_neg yes,I.diag]
  exact nn

theorem net_guess (lim : Strip.Limited I a R xs) (nn : 0 ≤ R) (room : R ≤ w)
    (member : u ∈ xs) :
    ∃ points ∈ words I.vertices 418, points ⊆ xs ∧
      (∀ y ∈ xs, retain I u w points y) ∧ Net (restrictTo I u w points) u w points := by
  obtain ⟨points,len,sub,cover⟩ := bins lim nn room u (2*I.d a u - 208*w) 416
  refine ⟨u::points,word_mem _ _ _ I.complete (Nat.succ_le_succ len),
    List.cons_subset.mpr ⟨member,sub⟩,?_,net_all I u (Rat.le_trans nn room) (.head _)⟩
  intro y m
  apply Bool.or_eq_true_iff.mpr
  by_cases far : 104*w < I.d u y
  · exact .inl (decide_eq_true far)
  have upper := I.triangle a u y
  have lower := I.triangle a y u
  rw [I.symm y u] at lower
  obtain ⟨z,n,h⟩ := cover y m (by grind) (by grind) (by grind)
  exact .inr (List.any_eq_true.mpr ⟨z,.tail _ n,decide_eq_true h⟩)

end Orienteering.Discount.Landmark
