import Orienteering.LeafBridge

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


variable {y : V}

def allRules (I : Instance V) (A : V → Bool) (lam : Rat) (a x y : V) (i j : Nat) :=
  let r := run I A lam
  (candidates r.periods).flatMap fun p => ruleMenu I r.periods r.last p a x y i j

theorem many_bound {α β : Type} (xs : List α) (f : α → List β)
    (le : ∀ x ∈ xs, (f x).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp le
    have := ih b
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The menu and the dual allocation are shared by all comparison walks,
all choices of the omitted rule, and all quotas in the resulting ranges. -/
theorem all_rules (I : Instance V) (fixed : A x = true) (finish : A y = true)
    (pos : 0 ≤ lam) (a : V) (i j : Nat) :
    let r := run I A lam
    let menu := allRules I A lam a x y i j
    menu.length ≤ 3 * I.vertices.length * I.vertices.length ∧
    (∀ e ∈ menu, e.credit ≤ value I (e.emit ++ [y]) ∧
      e.emit.length ≤ 2 * I.vertices.length + 1) ∧
    ∃ rows, Ledger I A lam r.periods r.last rows ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
      ∀ p ∈ candidates r.periods, ∀ q, value I (treeSet I A lam) < q →
        q ≤ value I (without I r.periods p) →
        ∃ e ∈ menu, q ≤ e.credit ∧
          e.cost ≤ 2 * (length I x y zs - (I.d a y - I.d a x)) +
            4 * lam * (q - reward I x y zs) + surcharge I rows r.periods x y zs := by
  let r := run I A lam
  have h := (record I A pos).1
  have whole := (spanning I pos fixed).2.1
  obtain ⟨rows,l⟩ := h.ledger
  have items p := rule_items h fixed finish whole p a i j
  refine ⟨?_,?_,rows,l,?_⟩
  · have card : (candidates r.periods).length ≤ 3 * I.vertices.length :=
      Nat.le_trans (List.length_filterMap_le ..) (length_bound I A pos)
    exact Nat.le_trans (many_bound _ _ (fun p _ => (items p).1)) (Nat.mul_le_mul_right _ card)
  · intro e m
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp m
    exact (items p).2 e mem
  intro zs incl p mem q lo hi
  let e := arc I A lam a x y i j
  let slot : Slot V := ⟨reward I x y zs,2*(length I x y zs - (I.d a y - I.d a x)),
    e,e,allRules I A lam a x y i j⟩
  have br := rule_bridge (a := a) (p := p) (i := i) (j := j) h l fixed finish whole zs incl
    slot rfl rfl (fun _ m => List.mem_flatMap.mpr ⟨p,mem,m⟩)
  exact br.cross (by grind) lo hi

end Orienteering.Growth.Param
