import Orienteering.CompletionIntegral
import Orienteering.WindowGuarantee

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

open Discount
variable {cs : List (Discount.Block V)} {E : List V} {b : Discount.Block V}


/-- A claim needs a time bound only if it meets one of our reserved
vertices. For such claims E gives a set of vertices covering them. -/
def Exceptions (q : State V) (anchors E : List V) (cs : List (Discount.Block V)) :=
  ∀ b ∈ cs, hits (members anchors) (accepts b.mask) →
    Discount.Divides q b ∧ ∃ u ∈ E, b.mask u

omit [DecidableEq V] in
theorem touched (visit : Discount.touches b H) :
    hits (onPath H) (accepts b.mask) := by
  obtain ⟨e,m,a⟩ := List.any_eq_true.mp visit
  rcases (Bool.or_eq_true ..).mp a with k | k
  · exact ⟨_,⟨e,m,.inl rfl⟩,k⟩
  exact ⟨_,⟨e,m,.inr rfl⟩,k⟩

def charge (H : Pairs V) (anchors E : List V) (q : State V) (b : Discount.Block V) :=
  unit H anchors (accepts b.mask)*b.weight +
    total (fun v => chargedAt (Divides q) v b) E

omit [DecidableEq V] in
theorem charge_pos (H : Pairs V) (anchors E : List V) (q : State V) (b : Discount.Block V) :
    0 ≤ charge H anchors E q b := by
  apply Rat.add_nonneg _ (total_nonneg _ (fun _ _ => Batch.charge_pos ..))
  apply Rat.mul_nonneg _ b.pos
  unfold unit
  split <;> decide

omit [DecidableEq V] in
theorem claim_le (exc : Exceptions q anchors E cs) (m : b ∈ cs) (visit : Discount.touches b H) :
    b.weight ≤ charge H anchors E q b := by
  unfold charge unit
  by_cases hit : hits (members anchors) (accepts b.mask)
  · obtain ⟨early,x,mx,bx⟩ := exc b m hit
    have le := one_le E (f := fun v => chargedAt (Divides q) v b)
      (fun _ _ => Batch.charge_pos ..) mx
    have eq : chargedAt (Divides q) x b = b.weight := if_pos ⟨early,bx⟩
    simp only [eq] at le
    rw [if_neg (fun a => a.2 hit),Rat.zero_mul,Rat.zero_add]
    exact le
  rw [if_pos (show credit H anchors (accepts b.mask) from ⟨touched visit,hit⟩),Rat.one_mul]
  have := total_nonneg E (f := fun v => chargedAt (Divides q) v b) (fun _ _ => Batch.charge_pos ..)
  grind

theorem early_cost (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) (tp : 0 ≤ t) (E : List V) :
    total (fun b => total (fun v => chargedAt (Divides (sample I A lam t)) v b) E)
      (increments (run I A lam).periods) ≤ (E.length : Rat)*t := by
  let F := Divides (sample I A lam t)
  let bs := increments (run I A lam).periods
  rw [swap bs E (fun b v => chargedAt F v b)]
  have each (v : V) : total (chargedAt F v) bs ≤ t :=
    early_bound (Growth.initial I A pos) tp (fun _ _ a => a) v
  induction E with
  | nil => change (0 : Rat) ≤ 0*t; grind
  | cons v vs ih =>
    rw [total,List.length_cons,Rat.natCast_add]
    have := each v
    grind

theorem refund_le (pos : 0 ≤ lam) (tp : 0 ≤ t)
    (once : cs.Sublist (increments (run I A lam).periods))
    (seen : ∀ b ∈ cs, Discount.touches b H)
    (exc : Exceptions (sample I A lam t) anchors E cs) :
    total Discount.Block.weight cs ≤ prices (run I A lam).periods (unit H anchors) +
      (E.length : Rat)*t := by
  have le := Path.compare_sum _ _ cs (fun b m => claim_le exc m (seen b m))
  have all := Rat.le_trans le (sublist_price once _ (charge_pos _ _ _ _))
  unfold charge at all
  rw [Path.add_sum,price_table (record I A pos).1] at all
  exact Rat.le_trans all (Rat.add_le_add_left.mpr (early_cost I A pos tp E))

end

end Orienteering.Growth.Completion
