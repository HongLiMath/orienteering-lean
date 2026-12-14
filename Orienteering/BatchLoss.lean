import Orienteering.Batch

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Batch
variable {p : Nat} {D : Rat} {jobs : List (Group V)} {j k : Group V}
  {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}

omit [DecidableEq V]


def capTwo (u : Rat) := if u ≤ 2 then u else 2

def excluded (I : Instance V) (walks : Group V → List (V × V)) (b : Block V) (j : Group V) :=
  decide (0 < load b (walks j)) && !acceptsPrice I j b

def loss (I : Instance V) (jobs : List (Group V)) (walks : Group V → List (V × V)) (b : Block V) :=
  if jobs.any (excluded I walks b) then 2*b.weight else 0

theorem load_pos (b : Block V) (es : List (V × V)) : 0 ≤ load b es :=
  total_nonneg es (fun e _ => by unfold crosses; split <;> grind)

theorem cap_nonneg {u : Rat} (h : 0 ≤ u) : 0 ≤ capTwo u := by unfold capTwo; split <;> grind

theorem cap_sum {x y : Rat} (l : 0 ≤ x) (r : 0 ≤ y) : capTwo (x+y) ≤ capTwo x + capTwo y := by
  unfold capTwo; split <;> split <;> split <;> grind

theorem combine_load (b : Block V) (jobs : List (Group V)) (walks : Group V → List (V × V)) :
    b.weight * capTwo (load b (jobs.flatMap walks)) ≤
      total (fun j => b.weight * capTwo (load b (walks j))) jobs := by
  induction jobs with
  | nil =>
    simp only [List.flatMap_nil,load,total,capTwo]
    split <;> grind
  | cons j jobs ih =>
    rw [List.flatMap_cons,show load b (walks j ++ jobs.flatMap walks) =
      load b (walks j) + load b (jobs.flatMap walks) from total_append _ _ _,total]
    have le := Rat.mul_le_mul_of_nonneg_left (cap_sum (load_pos b (walks j))
      (load_pos b (jobs.flatMap walks))) b.pos
    rw [Rat.mul_add] at le; grind

/-- Across all groups, charge at most two copies of the price for
a block excluded at a crossing, irrespective of the number of groups. -/
theorem pay_once (I : Instance V) (b : Block V) (jobs : List (Group V))
    (walks : Group V → List (V × V)) :
    b.weight * capTwo (load b (jobs.flatMap walks)) ≤
      total (fun j => if acceptsPrice I j b then b.weight * capTwo (load b (walks j)) else 0) jobs +
      loss I jobs walks b := by
  unfold loss
  split
  · have le := Rat.mul_le_mul_of_nonneg_left
      (show capTwo (load b (jobs.flatMap walks)) ≤ 2 by unfold capTwo; split <;> grind) b.pos
    have pos : 0 ≤ total
        (fun j => if acceptsPrice I j b then b.weight * capTwo (load b (walks j)) else 0) jobs := by
      apply total_nonneg
      intro j _
      split
      · exact Rat.mul_nonneg b.pos (cap_nonneg (load_pos _ _))
      exact Rat.le_refl
    grind
  next no =>
    rw [Rat.add_zero]
    apply Rat.le_trans (combine_load b jobs walks)
    apply Prune.Path.compare_sum
    intro j m
    split
    · exact Rat.le_refl
    next absent =>
      have le : ¬ 0 < load b (walks j) := fun h =>
        no (List.any_eq_true.mpr ⟨j,m,by simp [excluded,h,absent]⟩)
      have eq : load b (walks j) = 0 := Rat.le_antisymm (Rat.not_lt.mp le) (load_pos ..)
      rw [eq,capTwo]; split <;> grind


end Batch

end Orienteering.Discount
