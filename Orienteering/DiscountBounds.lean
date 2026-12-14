import Orienteering.EligibleTree

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


theorem frame_weight (s : Growth.State V) {t : Rat} (pos : 0 ≤ t) (vs : List V) :
    total Block.weight (vs.map (piece s t)) ≤ (vs.length : Rat) * t := by
  induction vs with
  | nil => simp [total,Rat.zero_mul]; exact Rat.le_refl
  | cons a vs ih =>
    have le : (piece s t a).weight ≤ t := by
      simp only [piece,nonnegative,Growth.State.increase]
      split <;> grind
    rw [List.length_cons,List.map_cons,total,Rat.natCast_add]
    grind

theorem increments_bound (h : History I A lam fs s) :
    (increments fs).length ≤ fs.length * I.vertices.length ∧
      total Block.weight (increments fs) ≤ (I.vertices.length : Rat) * time fs := by
  induction h with
  | beginRun => simp [increments,total,time,Rat.mul_zero]; exact Rat.le_refl
  | @event fs s o prev ok ih =>
    have n := nodup_length prev.sound.nodup (ys := I.vertices) (fun _ _ => I.complete _)
    have pos := delay prev.sound ok
    have le := Rat.le_trans (frame_weight s pos s.roots)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr n) pos)
    rw [increments,List.flatMap_append,List.flatMap_singleton,List.length_append,List.length_map,
      List.length_append,total_append,time_next,List.length_singleton,Nat.succ_mul]
    unfold increments at ih
    constructor
    · exact Nat.add_le_add ih.1 n
    dsimp only
    grind

theorem eligible_bounds (h : History I A lam fs s) (fixed : A x = true)
    (bound : ∀ y, I.d x y ≤ R) (qs : List (V × V)) :
    (eligible fs qs).length ≤ 3 * I.vertices.length * I.vertices.length ∧
      total Block.weight (eligible fs qs) ≤ (I.vertices.length : Rat) * R := by
  obtain ⟨len,price⟩ := increments_bound h
  have size : fs.length ≤ 3 * I.vertices.length := by have := h.rank; omega
  exact ⟨Nat.le_trans (List.length_filter_le ..)
    (Nat.le_trans len (Nat.mul_le_mul_right _ size)),
    Rat.le_trans (skip_nonneg (free qs) Block.weight (fun b _ => b.pos))
      (Rat.le_trans price (Rat.mul_le_mul_of_nonneg_left (h.deadline fixed bound)
        Rat.natCast_nonneg))⟩

theorem growth_estimate (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ R) {p : Nat} (pp : 0 < p) (r : Routes n qs ds) :
    let N := I.vertices.length
    let bs := eligible (run I A lam).periods qs
    let ps := growthFlow I A lam qs n p
    (∀ v, total (divergence v) ps = total (divergence v) qs) ∧
      objective (metric I) bs 1 ps ≤ objective (metric I) bs 1 ds + (N : Rat)*R/(p : Rat) ∧
      ps.length ≤ iterations qs n p * (qs.length * (n+1)) + 3*N*N*N := by
  obtain ⟨net,le,len⟩ := growth_flow I fixed pos pp r
  obtain ⟨count,price⟩ := eligible_bounds (record I A pos).1 fixed bound qs
  refine ⟨net,Rat.le_trans le ?_,Nat.le_trans len (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ count) _)⟩
  have hd : 0 < (p : Rat) := Rat.natCast_pos.mpr pp
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.add_mul,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hd),
    Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  grind

end Orienteering.Discount
