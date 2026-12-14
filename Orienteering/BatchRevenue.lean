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


def unionPaths (jobs : List (Group V)) (sol : Group V → List (Trip V)) :=
  jobs.flatMap sol

def allArcs (jobs : List (Group V)) (sol : Group V → List (Trip V)) :=
  arcs (unionPaths jobs sol)

omit [DecidableEq V] in
theorem touches_more (m : j ∈ jobs) (hit : touches b (arcs (sol j))) :
    touches b (allArcs jobs sol) := by
  obtain ⟨e,me,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨t,mt,mem⟩ := List.mem_flatMap.mp me
  exact List.any_eq_true.mpr ⟨e,List.mem_flatMap.mpr ⟨t,List.mem_flatMap.mpr ⟨j,m,mt⟩,mem⟩,yes⟩

omit [DecidableEq V] in
theorem h_sum (jobs : List (Group V)) (sol : Group V → List (Trip V)) (g : V × V → Rat) :
    total g (allArcs jobs sol) = total (fun j => total g (arcs (sol j))) jobs := by
  unfold allArcs unionPaths arcs
  rw [List.flatMap_assoc,total_flat]

theorem weight_le (I : Instance V) (fs : List (Frame V)) (sep : Disjoint jobs) :
    total (fun j => total Block.weight (table I fs j)) jobs ≤ total Block.weight (increments fs) := by
  rw [batch_sum I fs jobs (fun _ b => b.weight)]
  apply Prune.Path.compare_sum
  intro b mb
  rcases unique_price sep (inhabited mb) I (fun _ => b.weight) with z | ⟨_,_,_,eq⟩
  · rw [z]; exact b.pos
  rw [eq]; exact Rat.le_refl

/-- A qualified block can be used by at most one group. This permits
one global rebate, even if outside paths visit additional blocks. -/
theorem rebate_le (I : Instance V) (fs : List (Frame V)) (sol : Group V → List (Trip V))
    (sep : Disjoint jobs) :
    total (fun j => rebate (table I fs j) (sol j)) jobs ≤
    rebate (increments fs) (unionPaths jobs sol) := by
  unfold rebate
  rw [batch_sum I fs jobs (fun j b => if touches b (arcs (sol j)) then 2*b.weight else 0)]
  apply Prune.Path.compare_sum
  intro b mb
  have pos : 0 ≤ 2*b.weight := by have := b.pos; grind
  rcases unique_price sep (inhabited mb) I
      (fun j => if touches b (arcs (sol j)) then 2*b.weight else 0) with z | ⟨j,m,_,eq⟩
  · rw [z]; split <;> grind
  rw [eq]
  split
  · next yes =>
    rw [if_pos (show touches b (arcs (unionPaths jobs sol)) from touches_more m yes)]
    exact Rat.le_refl
  split <;> grind

theorem batch_error (I : Instance V) (fs : List (Frame V)) (sep : Disjoint jobs)
    (p : Nat) (pp : 0 < p) :
    total (fun j => total Block.weight (table I fs j)/(p : Rat)) jobs ≤
    total Block.weight (increments fs)/(p : Rat) := by
  have eq (xs : List (Group V)) :
      total (fun j => total Block.weight (table I fs j)/(p : Rat)) xs * (p : Rat) =
      total (fun j => total Block.weight (table I fs j)) xs := by
    induction xs with
    | nil => simp only [total]; grind
    | cons j xs ih =>
      rw [total,total,Rat.add_mul,ih,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp))]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pp)
  rw [eq,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp))]
  exact weight_le _ _ sep


end Batch

end Orienteering.Discount
