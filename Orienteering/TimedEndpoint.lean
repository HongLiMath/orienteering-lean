import Orienteering.TimedEstimate

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

theorem inner (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (mk : k ≤ m)
    (a : l < u) (b : u ≤ z) (c : z < r) (w : Weights g) :
    let left := amount I A u ((k : Rat)*η) g
    let right := amount I A z ((k : Rat)*η) g
    let loss := 2 * error I.vertices.length η
    left ≤ right + loss ∧ right ≤ left + loss := by
  have low := (local_gap here pair).low
  have p : 0 ≤ u := by grind
  have q := Rat.le_trans p b
  have same : approximation I A u η k g = approximation I A z η k g := by
    apply congr_total
    intro i mem
    have mi := Nat.le_trans (Nat.le_of_lt (List.mem_range.mp mem)) mk
    have agree := partition_agreement here pair fixed mesh mi a b c
    have clock := Rat.mul_nonneg (Rat.natCast_nonneg (a := i)) mesh
    obtain ⟨_,_,su⟩ := sample_course I fixed p clock
    obtain ⟨_,_,sz⟩ := sample_course I fixed q clock
    rw [rate_equal su.sound sz.sound agree]
  have leftBound := sampled (I := I) fixed w p mesh k
  have rightBound := sampled (I := I) fixed w q mesh k
  unfold Dist at leftBound rightBound
  rw [same] at leftBound
  grind


theorem endpoint (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (mk : k ≤ m)
    (w : Weights g) :
    Dist (amount I A l ((k : Rat)*η) g) (amount I A r ((k : Rat)*η) g)
      (2 * error I.vertices.length η) := by
  have h := local_gap here pair
  have clock : 0 ≤ (k : Rat)*η := Rat.mul_nonneg Rat.natCast_nonneg mesh
  have low := h.low
  have le := h.order
  by_cases eq : l = r
  · subst r
    have := error_pos I.vertices.length mesh
    unfold Dist
    grind
  have width : l < r := by grind
  let f := fun z => amount I A z ((k : Rat)*η) g
  have left (u) (lo : l < u) : Dist (f l) (f u) ((u-l)*scale I) :=
    continuous I fixed w low (by grind) clock
  have right (v) (lo : l < v) (hi : v < r) : Dist (f v) (f r) ((r-v)*scale I) :=
    continuous I fixed w (by grind) (by grind) clock
  have mid (u v) (lo : l < u) (le : u ≤ v) (hi : v < r) :
      Dist (f u) (f v) (2 * error I.vertices.length η) :=
    inner here pair fixed mesh mk lo le hi w
  constructor
  · exact closure (f := f) width (scale_pos I)
      (fun u v a b c => (mid u v a b c).1) (fun u a => (left u a).1)
      (fun v a b => (right v a b).1)
  · have rev := closure (f := fun y => -f y) (e := 2 * error I.vertices.length η)
      width (scale_pos I)
      (by intro u v a b c; have := (mid u v a b c).2; grind)
      (by intro u a; have := (left u a).2; grind)
      (by intro v a b; have := (right v a b).2; grind)
    change f r ≤ f l + _
    grind

end Orienteering.Growth.Param.Timed
