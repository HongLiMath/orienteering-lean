import Orienteering.CommonEndpoints

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us : V → List (Atom V)} {a : V} {u v : Nat}

/-- The change of pruning rules at the two endpoints uses only the
earlier multiplier. It remains to bridge the two scores with the
common rules fixed while changing the tree. -/
theorem endpoint_rules (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (start : A x = true) (finish : A y = true) (mesh : 0 ≤ η)
    (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit) (a : V) (i j : Nat) :
    let table := finalMenu I A l r a x y i j
    let g := run I A r
    jointScore I A l r l ≤ value I (treeSet I A l) ∧
    table.length ≤ (3*I.vertices.length + 1) * I.vertices.length * I.vertices.length ∧
    (∀ e ∈ table, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1) ∧
    ∃ rows, Ledger I A r g.periods g.last rows ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
        ∀ slot : Slot V, slot.target = reward I x y zs →
          slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)) →
          table ⊆ slot.menu →
          Bridge slot (4*l) (Addition.budget I rows g.periods x y zs η)
            (jointScore I A l r r) (value I (treeSet I A r)) := by
  have gap := local_gap here pair
  have pos := Rat.le_trans gap.low gap.order
  obtain ⟨rows,k⟩ := (record I A pos).1.ledger
  have env := at_grid here pair start mesh cover diam k
  have item := env.release_size start finish a i j
  have size : (jointRules I A l r).length ≤ (3*I.vertices.length + 1) * I.vertices.length :=
    Nat.le_trans (commonRules_size ..)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (length_bound I A pos)))
  refine ⟨joint_left I start gap.low pos,Nat.le_trans item.1 (Nat.mul_le_mul_right _ size),
    item.2,rows,k,?_⟩
  intro zs incl slot target base mem
  rw [joint_right I start gap.low pos]
  exact env.release_bridge (a := a) (i := i) (j := j) start finish zs incl slot target base mem

end Orienteering.Growth.Param
