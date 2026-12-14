import Orienteering.BandAxisHandle

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}

open RouteTable
variable {lo hi : Strip.State V} {o : List V}

variable {c : Parameters} {γ : Rat} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}

variable {area : Area I a R} {R' : Rat}


omit [DecidableEq V] in
theorem count_refined (m : Nat) (vs : List V) :
    (refined m vs).length ≤ vs.length*(m+1) := by
  induction vs with
  | nil => simp [refined]
  | cons x xs ih =>
    cases xs with
    | nil => simp [refined,Refine.expand]
    | cons y ys =>
      rw [refined_pair,List.length_cons,List.length_append,trail,List.length_map,
        List.length_range,List.length_cons,Nat.succ_mul]
      omega

omit [DecidableEq V] in
theorem enough_vertices (I : Instance V) (m : Nat) (a : V) :
    Grid.size I * (m+1) ≤ 2*((subdivide I m).vertices.length+1) := by
  have h := I.complete a
  have hp : 1 ≤ I.vertices.length := List.length_pos_of_mem h
  have one : m ≤ I.vertices.length*m := Nat.le_mul_of_pos_left m hp
  have two := Nat.le_trans one (Nat.mul_le_mul_left I.vertices.length one)
  have t := Nat.mul_le_mul_left I.vertices.length one
  change (I.vertices.length+1)*(m+1) ≤ 2*((Refine.all I m).length+1)
  rw [all_length,Nat.succ_mul,Nat.mul_succ]
  omega

omit [DecidableEq V] in
theorem share_bound (a : V) (m : Nat) (nn : 0 ≤ α) (small : 256*α ≤ R) :
    ((m+1:Nat):Rat)*shareOf (subdivide I m).vertices.length α ≤ Grid.unit I R := by
  have cp := Rat.natCast_le_natCast.mpr (enough_vertices I m a)
  have b := Rat.mul_le_mul_of_nonneg_right cp (share_nn (subdivide I m).vertices.length nn)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.mul_assoc,
    Rat.mul_assoc (a := ((2:Nat):Rat)),share_eq] at b
  apply Rat.le_of_mul_le_mul_left _ (Grid.factor I)
  rw [Grid.unit_eq]
  grind

omit [DecidableEq V] in
theorem share_total (a : V) (m : Nat) (nn : 0 ≤ α) (small : 256*α ≤ R) (vs : List V) :
    ((refined m vs).length:Rat)*shareOf (subdivide I m).vertices.length α ≤
      (vs.length:Rat)*Grid.unit I R := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (count_refined m vs))
    (share_nn (subdivide I m).vertices.length nn)
  rw [Rat.natCast_mul,Rat.mul_assoc] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (share_bound a m nn small)
    Rat.natCast_nonneg)

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
