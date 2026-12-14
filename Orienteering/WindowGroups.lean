import Orienteering.PriceOrPack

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


variable {Z : List V} {ρ t : Rat} {l r a : V} {zs links : List (V × V)}

/-- Selected comparison steps may be permuted or reversed. Test with
all nonnegative symmetric costs, including the residual metric costs
and each cut indicator. -/
def Contained (es ds : List (V × V)) :=
  ∀ g : V × V → Rat, (∀ e, 0 ≤ g e) → (∀ x y, g (x,y) = g (y,x)) →
    total g es ≤ total g ds

omit [DecidableEq V] in
theorem cut_sym (b : Block V) (x y : V) : crosses b (x,y) = crosses b (y,x) := by
  unfold crosses; dsimp only; grind

theorem interior_le (h : History I A lam fs s) (sub : Contained es ds) :
    objective (metric I) (increments fs) 1 es ≤ objective (metric I) (increments fs) 1 ds := by
  have rp : ∀ e, 0 ≤ residual (metric I) (increments fs) e := by
    rintro ⟨u,v⟩
    unfold residual metric
    rw [incremental_price h]
    have := h.feasible u v
    dsimp only; grind
  have base := sub _ rp (fun x y => by
    unfold residual metric
    simp only [I.symm x y,cut_sym _ x y])
  have pen : total (fun b => penalty b (load b es)) (increments fs) ≤
      total (fun b => penalty b (load b ds)) (increments fs) := by
    apply Prune.Path.compare_sum
    intro b _
    exact penalty_mono b (sub (crosses b) (fun _ => by unfold crosses; split <;> grind) (cut_sym b))
  rw [← due_eq,← due_eq,due,due]
  grind

theorem error_bound (h : History I A lam fs s) (fixed : A x = true)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) :
    error fs p ≤ (I.vertices.length : Rat)*D/(p : Rat) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pp)
  rw [error,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp)),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp))]
  exact Rat.le_trans (increments_bound h).2
    (Rat.mul_le_mul_of_nonneg_left (h.deadline fixed bound) Rat.natCast_nonneg)

theorem good.net (ok : good jobs sol) (v : V) :
    total (divergence v) (allArcs jobs sol) = total (divergence v) (jobs.flatMap Group.qs) := by
  rw [h_sum,total_flat]
  exact congr_total _ (fun j m => (ok j m).1.net v)

theorem good.long (I : Instance V) (ok : good jobs sol)
    (req : ∀ v, total (divergence v) (jobs.flatMap Group.qs ++ links) =
      total (divergence v) (requests l r zs))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (sep : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    2*(I.d a r - I.d a l) + Transport.span I zs ≤
      2 * total (metric I) (allArcs jobs sol ++ links) := by
  let es := allArcs jobs sol ++ links
  have bal : Transport.Balance l r zs (asFlow es) := by
    intro v
    rw [as_net,← request_net,← req]
    unfold es
    rw [total_append,ok.net,total_append]
  have pos : ∀ e ∈ asFlow es, 0 ≤ e.amount := by
    intro e m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact show (0 : Rat) ≤ 1 by decide
  rw [← volume_eq]
  exact (Transport.reversal I a R sizes sep dev pos bal).2


end Batch

end Orienteering.Discount
