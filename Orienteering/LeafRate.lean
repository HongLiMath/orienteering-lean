import Orienteering.LeafMenu

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

def onChain (S : Region V) (v : V) (D : Region V) : Rat :=
  if Prune.Sub D S ∧ D v then 1 else 0

omit [DecidableEq V] in
theorem chain_sum {cs : Cells V} (dis : Apart cs) (nd : cs.Nodup) :
    total (onChain S v) cs = (chainUnit cs v S : Rat) := by
  unfold chainUnit
  split
  · next hit =>
    obtain ⟨D,m,dv,sub⟩ := hit
    have eq := single_sum nd D (fun _ => (1 : Rat))
    rw [if_pos m] at eq
    refine Eq.trans (congr_total _ ?_) (eq.trans (by simp))
    intro B b
    unfold onChain
    by_cases same : B = D
    · subst B; simp [dv,sub]
    have no : ¬ B v := fun bv => dis b m same bv dv
    simp [same,no]
  · next none =>
    change _ = (0 : Rat)
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    exact fun D m => if_neg (fun h => none ⟨D,m,h.2,h.1⟩)

theorem chain_rate (a : Sound I A s) (t : Rat) (hit : F v) (S : Region V) :
    period s t (onChain S v) = (chainUnit (groups s F true) v S : Rat) * t := by
  rw [period_groups _ _ F _ (fun r miss =>
    if_neg (fun h => miss ⟨v,hit,h.2⟩))]
  have dis : Apart (groups s F true) := fun _ _ m n =>
    partition_apart s F (List.mem_append.mpr (.inl m)) (List.mem_append.mpr (.inl n))
  have nd := (List.nodup_append.mp (partition_nodup (F := F) a)).1
  rw [chain_sum dis nd]

omit [DecidableEq V] in
theorem chain_pay_eq (I : Instance V) (rows : V → List (Atom V)) (S : Region V) (v : V) :
    total (chainPay S v) (I.vertices.flatMap rows) = chainPrice I rows S v := by
  have app (xs ys : List (Atom V)) :
      total (chainPay S v) (xs ++ ys) = total (chainPay S v) xs + total (chainPay S v) ys := by
    induction xs with
    | nil => simp [total,Rat.zero_add]
    | cons d xs ih => rw [List.cons_append,total,ih,total,Rat.add_assoc]
  unfold chainPrice
  induction I.vertices with
  | nil => rfl
  | cons z zs ih => rw [List.flatMap_cons,app,ih,total]

theorem price_chain (l : Ledger I A lam fs s rows) (S : Region V) (v : V) :
    prices fs (onChain S v) = chainPrice I rows S v := by
  rw [← l.measure,← chain_pay_eq]
  apply congr_total
  intro d _
  simp only [onChain,chainPay]
  split <;> grind

end

end Orienteering.Growth.Param
