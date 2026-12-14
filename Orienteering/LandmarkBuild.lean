import Orienteering.LandmarkInterior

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


/-- The list is guessed before running the growth procedure. A vertex
in the list is permanent. Blocks meeting the list are left out of
both scans and their credits will be considered separately. -/
def mark (r : Settings V) (pins : List V) : Settings V :=
  {r with fixed := fun y => r.fixed y || decide (y ∈ pins)
          zone := {r.zone with vet := fun y => r.zone.vet y && !decide (y ∈ pins)}}

theorem pin_fixed (r : Settings V) (h : y ∈ pins) : (mark r pins).fixed y := by
  simp [mark,h]

theorem vet_pin (r : Settings V) (h : y ∈ pins) : ¬ (mark r pins).zone.vet y := by
  simp [mark,h]

include ok in
theorem marked_valid (pins : List V) : Valid I (mark r pins) x :=
  ⟨Bool.or_eq_true_iff.mpr (.inl ok.fixed),ok.pos,ok.bound,ok.pp⟩

def build (I : Instance V) (r : Settings V) (u v : V) (ys : List V) :=
  let s := mark r (route u v ys)
  let qs := requests u v ys
  (closeBest I s u v qs, fullTour I s u v qs)

structure Built (I : Instance V) [DecidableEq V] (r : Settings V)
    (u v : V) (xs ys : List V) (out : List (Trip V) × List (Trip V)) : Prop where
  first : Bounded I r (route u v ys) u v (requests u v ys) out.1
  second : Bounded I r (route u v ys) u v (requests u v ys) out.2
  one : out.2.length = 1
  visits : ∀ w ∈ route u v ys, onPath (arcs out.2) w
  gain : total (metric I) (requests u v ys) ≤ 28*profit I (r.blocks I) (arcs out.1) +
    20*slack I r [] (requests u v ys) (Prune.Path.steps u v xs) + 14*I.d u v
  bonus : -slack I r [] (requests u v ys) (Prune.Path.steps u v xs) - I.d u v ≤
      profit I (r.blocks I) (arcs out.2)

include ok in
theorem build_spec (sub : ys.Sublist xs) (size : xs.length + 1 ≤ r.count)
    (inside : ∀ w ∈ route u v xs, r.zone.allowed w) :
    Built I (mark r (route u v ys)) u v xs ys (build I r u v ys) := by
  let pins := route u v ys
  let s := mark r pins
  have valid := marked_valid ok pins
  have row : Row s.zone pins u v (requests u v ys) := req_row (by
    intro w m
    exact inside w (((sub.append (List.Sublist.refl [v])).cons₂ u).subset m))
  have cmp := compare_segments (r := s) sub size inside (fun _ m => vet_pin r m)
  have cnt : 1 ≤ s.count := Nat.le_trans (Nat.le_add_left 1 _) size
  have a := close_best valid row cmp cnt
  have b := full_spec valid row cmp cnt
  exact ⟨a.1,b.1,b.2.1,b.2.2.1,a.2,b.2.2.2⟩

include ok in
theorem heavy_build (heavy : Refine.Heavy I k t u (xs++[v]))
    (size : xs.length+1 ≤ r.count) (inside : ∀ w ∈ route u v xs, r.zone.allowed w) :
    ∃ ys ∈ Refine.landmarks I k, ys.Sublist xs ∧
      (k:Rat)*t ≤ total (metric I) (requests u v ys) ∧
      Built I (mark r (route u v ys)) u v xs ys (build I r u v ys) := by
  obtain ⟨ys,m,sub,dist⟩ := heavy_order heavy
  exact ⟨ys,m,sub,dist,build_spec ok sub size inside⟩

end Orienteering.Discount.Landmark
