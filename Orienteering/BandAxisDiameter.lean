import Orienteering.BandAxisLengths

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

omit [DecidableEq V] in
theorem restricted_distance {cap : Rat} (I : Instance V) (p : V → Rat) (nn : 0 ≤ β)
    (bound : ∀ x y, I.d x y ≤ cap) (us : List V) (x y : V) :
    (impose I p β nn us).d x y ≤ ((us.length:Rat)+1)*cap := by
  have pos := Rat.le_trans (I.nonneg x x) (bound x x)
  have ub : total (toll p β cap x y) us ≤ (us.length:Rat)*cap := by
    induction us with
    | nil => simp only [total,List.length_nil]; grind
    | cons z us ih =>
      rw [total,List.length_cons,Rat.natCast_add,Rat.add_mul,toll]
      split <;> grind
  apply Rat.le_trans (distance_toll I p nn bound us x y)
  rw [Rat.add_mul]
  grind

theorem posts_bound (x y : V) (bd : Bounded M U w) : (posts x y w).length ≤ 2*M := by
  suffices ∀ ps : List (Part V),
      ((gaps ps).flatMap (ends x y)).length ≤ 2*ps.length from
    Nat.le_trans (this w.steps) (Nat.mul_le_mul_left _ bd.2.2.1)
  intro ps
  induction ps with
  | nil => simp [gaps]
  | cons q ps ih =>
    cases q with
    | win => simp only [gaps,List.length_cons]; omega
    | gap e =>
      simp only [gaps,List.flatMap_cons,List.length_append,List.length_cons]
      have le : (ends x y e).length ≤ 2 := by unfold ends; split <;> split <;> simp
      omega

omit [DecidableEq V] in
theorem radius_many (nn : 0 ≤ β) (root : mask I p us β x)
    (nz : us ≠ []) (u v : V) :
    (Carve.Band.Boundary.common I p x us β nn).d u v ≤
      ((us.length:Rat)+1)*(2*envelope I β) := by
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil us nz
  exact restricted_distance _ _ nn (focus_bound root m) us u v

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
