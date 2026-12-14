import Orienteering.DiscountBounds

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {src dst : List V} {v : V} {ps : List (V × V)}


theorem perm_total {U : Type} {xs ys : List U} (p : xs.Perm ys) (g : U → Rat) :
    total g xs = total g ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total]; grind
  | trans _ _ ih ij => exact ih.trans ij

def count (v : V) (xs : List V) := total (fun x => if x = v then 1 else 0) xs

def Units (src dst : List V) (es : List (V × V)) :=
  ∀ v, total (divergence v) es = count v src - count v dst

theorem request_units (eq : ∀ v, total (divergence v) es = total (divergence v) qs) :
    Units (qs.map Prod.fst) (qs.map Prod.snd) es := by
  intro v
  rw [eq]
  clear eq
  induction qs with
  | nil => simp only [total,count]; grind
  | cons e qs ih => simp only [List.map_cons,count,total,divergence] at ih ⊢; grind

theorem count_erase (m : x ∈ dst) (v : V) :
    count v dst = (if x = v then 1 else 0) + count v (dst.erase x) :=
  perm_total (List.perm_cons_erase m) _

theorem Units.stop (h : Units (x :: src) dst es) (m : x ∈ dst) :
    Units src (dst.erase x) es := by
  intro v
  rw [h,count_erase m]
  unfold count
  rw [total]
  grind

theorem Units.travel (h : Units (x :: src) dst es) (m : (x,y) ∈ es) :
    Units (y :: src) dst (es.erase (x,y)) := by
  intro v
  have eq := h v
  rw [perm_total (List.perm_cons_erase m) (divergence v),total] at eq
  simp only [count,total,divergence] at eq ⊢; grind

def outgoing (x : V) (es : List (V × V)) := es.find? (fun e => decide (e.1 = x))

theorem Units.outgoing (h : Units (x :: src) dst es) (no : x ∉ dst) :
    ∃ y, Discount.outgoing x es = some (x,y) ∧ (x,y) ∈ es := by
  unfold Discount.outgoing
  cases found : es.find? (fun e => decide (e.1 = x)) with
  | some e =>
    obtain ⟨a,y⟩ := e
    have eq : a = x := of_decide_eq_true (List.find?_some (p := fun e : V × V => decide (e.1 = x)) found)
    subst a
    exact ⟨y,rfl,List.mem_of_find?_eq_some found⟩
  | none =>
    have sink : count x dst = 0 := by
      rw [← Prune.sum_zero dst]
      apply congr_total
      intro y m
      have ne : y ≠ x := fun eq => no (eq ▸ m)
      exact if_neg ne
    have source : 0 ≤ count x src := total_nonneg src (fun _ _ => by split <;> grind)
    have ub : total (divergence x) es ≤ 0 := by
      rw [← Prune.sum_zero es]
      apply Prune.Path.compare_sum
      intro e m
      have neq : e.1 ≠ x := fun eq => List.find?_eq_none.mp found _ m (decide_eq_true eq)
      unfold divergence; rw [if_neg neq]; split <;> grind
    rw [h,sink] at ub
    unfold count at source ub
    rw [total,if_pos rfl] at ub
    grind

end Orienteering.Discount
