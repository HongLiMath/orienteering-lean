import Orienteering.MiddlePath

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us ws : V → List (Atom V)}


def middleMenu (I : Instance V) (A : V → Bool) (l r : Rat) (a x y : V) (i j : Nat) :=
  let f := run I A l
  let b := completeTree I A r
  Wood.acrossTrees I (completeTree I A l) b f.periods f.last (jointRules I A l r) a x y i j b.links

noncomputable def middleCost (I : Instance V) (A : V → Bool) (l η : Rat)
    (us : V → List (Atom V)) (x y : V) (zs : List V) :=
  Middle.budget I us (run I A l).periods x y zs η (2 * error I.vertices.length η)
    (3 * I.vertices.length + 1)

theorem middle_exchange (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (start : A x = true) (finish : A y = true) (mesh : 0 ≤ η)
    (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit) (a : V) (i j : Nat) :
    let table := middleMenu I A l r a x y i j
    let f := run I A l
    table.length ≤ 3 * I.vertices.length * I.vertices.length ∧
    (∀ e ∈ table, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1) ∧
    ∃ us, Ledger I A l f.periods f.last us ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
        ∀ slot : Slot V, slot.target = reward I x y zs →
          slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)) →
          table ⊆ slot.menu →
          Bridge slot (4*l) (middleCost I A l η us x y zs)
            (jointScore I A l r l) (jointScore I A l r r) := by
  have gap := local_gap here pair
  have pos := Rat.le_trans gap.low gap.order
  have hf := (record I A gap.low).1
  obtain ⟨rows,k⟩ := hf.ledger
  have env := middle_at_grid here pair start mesh cover diam k
  have left := complete_tree I start gap.low
  have right := complete_tree I start pos
  let H := joint (run I A l).periods (run I A l).last (run I A r).periods (run I A r).last
  have initial : Wood.Retains (completeTree I A l) H := fun _ d => hf.subtree d.1
  have last : Wood.Retains (completeTree I A r) H := fun _ d => env.right.subtree d.2
  let b := completeTree I A r
  have dest : ∀ e ∈ b.links, b.graph.edge e.1 e.2 := fun _ m => .inl m
  have item := Wood.across_size hf env.right start finish left right initial last a i j _ dest
  refine ⟨Nat.le_trans item.1 (Nat.mul_le_mul_right _ (complete_size I A pos)),item.2,rows,k,?_⟩
  intro zs incl slot target base mem
  have old : CloseEdges I (run I A l).periods (completeTree I A l) (2 * error I.vertices.length η) := by
    intro u v e
    rw [hf.tight e]
    have := env.nonneg
    grind
  have goal : CloseEdges I (run I A l).periods b (2 * error I.vertices.length η) :=
    fun _ _ e => exchange_cost here pair start mesh (fun z => Rat.le_trans (diam z) cover) e
  exact Wood.across_bridge (a := a) (i := i) (j := j) env start finish zs incl left right
    initial last old goal (complete_size I A gap.low) slot target base _ dest
    (fun _ e => .inr e) mem

end Orienteering.Growth.Param
