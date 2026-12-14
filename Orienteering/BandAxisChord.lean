import Orienteering.BandAxisJoined

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}


/-- Use the same coefficients for all distance coordinates. -/
structure Chord (I : Instance V) (p : Node V m) (x y : V) (l r : Rat) : Prop where
  left : 0 ≤ l
  right : 0 ≤ r
  sum : l+r = 1
  coord : ∀ v, coordOf I p v = l*I.d x v + r*I.d y v

omit [DecidableEq V] in
theorem endpoint (I : Instance V) (x : V) (m : Nat) :
    Chord (m := m) I (.inl x) x x 1 0 := by
  refine ⟨by decide,Rat.le_refl,Rat.add_zero _,fun v => ?_⟩
  change I.d x v = _
  grind

omit [DecidableEq V] in
theorem on_edge (I : Instance V) (mem : p ∈ trail x y m m) :
    ∃ l r, Chord I p x y l r := by
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp mk
  have le : k+1 ≤ m+1 := by omega
  let r := ((k+1:Nat):Rat)/((m+1:Nat):Rat)
  have d := divisor m
  have e : r*((m+1:Nat):Rat) = ((k+1:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt d)
  have rp : 0 ≤ r := by
    apply Rat.not_lt.mp
    intro h
    have u := Rat.mul_lt_mul_of_pos_right h d
    have t := divisor k
    grind
  have lp : 0 ≤ 1-r := by
    apply Rat.not_lt.mp
    intro h
    have u := Rat.mul_lt_mul_of_pos_right (show 1 < r by grind) d
    have t := Rat.natCast_le_natCast.mpr le
    grind
  refine ⟨1-r,r,lp,rp,by grind,fun v => ?_⟩
  rw [site_value I x y v le,interpolant]
  let h := I.d y v - I.d x v
  have hr : ((k+1:Nat):Rat)*(h/((m+1:Nat):Rat)) = r*h := by
    rw [← e,Rat.mul_assoc,Rat.mul_comm ((m+1:Nat):Rat),Rat.div_mul_cancel (Rat.ne_of_gt d)]
  dsimp only [h] at hr
  rw [hr]
  grind

omit [DecidableEq V] in
theorem range (I : Instance V) (p q : Node V m) (v : V) :
    coordOf I p v - coordOf I q v ≤ (subdivide I m).d p q := by
  have h := coord_le I p q v
  change _ ≤ dist I p q
  unfold Prune.Trim.gap at h
  split at h <;> grind

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
