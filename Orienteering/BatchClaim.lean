import Orienteering.BatchRevenue
import Orienteering.BatchLoss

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


def claim (I : Instance V) (jobs : List (Group V)) (sol : Group V → List (Trip V))
    (b : Block V) := jobs.any fun j => acceptsPrice I j b && touches b (arcs (sol j))

def claimed (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (sol : Group V → List (Trip V)) :=
  (increments fs).filter (claim I jobs sol)

omit [DecidableEq V] in
theorem one_claim (I : Instance V) (sep : Disjoint jobs) (u : ∃ x, b.mask x)
    (sol : Group V → List (Trip V)) :
    total (fun j => if acceptsPrice I j b then
      (if touches b (arcs (sol j)) then 2*b.weight else 0) else 0) jobs =
    if claim I jobs sol b then 2*b.weight else 0 := by
  induction jobs with
  | nil => simp [claim,total]
  | cons j jobs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    have eq : claim I (j :: jobs) sol b =
        ((acceptsPrice I j b && touches b (arcs (sol j))) || claim I jobs sol b) := by
      simp only [claim,List.any_cons]
    rw [total,ih tail,eq]
    cases h : acceptsPrice I j b with
    | false => simp [Rat.zero_add]
    | true =>
      have no : ¬claim I jobs sol b := by
        intro hit
        obtain ⟨k,m,yes⟩ := List.any_eq_true.mp hit
        exact exclusive (head _ m) u h (Bool.and_eq_true _ _ |>.mp yes).1
      simp [Bool.eq_false_iff.mpr no,Rat.add_zero]

theorem claim_sum (I : Instance V) (fs : List (Frame V)) (sep : Disjoint jobs)
    (sol : Group V → List (Trip V)) :
    total (fun j => rebate (table I fs j) (sol j)) jobs =
    2 * total Block.weight (claimed I fs jobs sol) := by
  unfold rebate claimed
  rw [batch_sum I fs jobs (fun j b => if touches b (arcs (sol j)) then 2*b.weight else 0),
      ← total_scale,sum_filter]
  apply congr_total
  intro b mb
  exact one_claim I sep (inhabited mb) sol

theorem claim_spec (k : b ∈ claimed I fs jobs sol) :
    b ∈ increments fs ∧ touches b (allArcs jobs sol) ∧
    ∃ j ∈ jobs, b ∈ table I fs j ∧ touches b (arcs (sol j)) := by
  obtain ⟨mb,yes⟩ := List.mem_filter.mp k
  obtain ⟨j,m,h⟩ := List.any_eq_true.mp yes
  obtain ⟨c,t⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨mb,touches_more m t,j,m,by rw [table_eq]; exact List.mem_filter.mpr ⟨mb,c⟩,t⟩

theorem compare_total (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (walks : Group V → List (V × V)) :
    total (fun j => objective (metric I) (table I fs j) 1 (walks j)) jobs ≤
      objective (metric I) (increments fs) 1 (jobs.flatMap walks) +
        total (loss I jobs walks) (increments fs) := by
  have le := Prune.Path.compare_sum _ _ (increments fs) (fun b _ => pay_once I b jobs walks)
  rw [Prune.Path.add_sum,← batch_sum I fs jobs
    (fun j b => b.weight * capTwo (load b (walks j)))] at le
  simp only [objective,Rat.mul_one,Prune.sum_sub,total_flat]
  unfold capTwo at le
  grind


end Batch

end Orienteering.Discount
