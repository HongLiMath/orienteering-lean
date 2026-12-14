import Orienteering.EdgeConflict

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


variable {l r limit : Rat} {js : List Job} {y : V}

def aligned (I : Instance V) (A : V → Bool) (l r : Rat) :=
  Wood.align I (completeTree I A r) (run I A l).periods

def edgeMenu (I : Instance V) (A : V → Bool) (l r : Rat) (a x y : V) (i j : Nat) :=
  let q := run I A l
  let b := aligned I A l r
  Wood.collectMenus I (completeTree I A l) b (blockList I q.periods q.last)
    (candidates q.periods) a x y i j b.links

def alignedCredit (I : Instance V) (A : V → Bool) (l r : Rat) :=
  Wood.score I (aligned I A l r) (candidates (run I A l).periods)

/-- This intermediate target is determined by both actual records.
The theorem makes no assumption that the two hierarchies agree. -/
theorem adjacent_edges (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (start : A x = true) (finish : A y = true)
    (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (a : V) (i j : Nat) :
    let q := run I A l
    let table := edgeMenu I A l r a x y i j
    table.length ≤ 3 * I.vertices.length * I.vertices.length ∧
    (∀ e ∈ table, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1) ∧
    ∃ rows, Ledger I A l q.periods q.last rows ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
        ∀ k, value I (treeSet I A l) < k → k ≤ alignedCredit I A l r →
          ∃ e ∈ table, k ≤ e.credit ∧ e.cost ≤ 2*(length I x y zs - (I.d a y - I.d a x)) +
            4*l*(k - reward I x y zs) +
              (surcharge I rows q.periods x y zs +
                2 * (((3 * I.vertices.length + 1 : Nat) : Rat) * (2 * error I.vertices.length η))) := by
  have gap := local_gap here pair
  have h := (record I A gap.low).1
  have fixed := complete_tree I start gap.low
  have right := complete_tree I start (Rat.le_trans gap.low gap.order)
  have endTree := Wood.align_tree I start gap.low right
  have le : 0 ≤ 2 * error I.vertices.length η :=
    Rat.mul_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg mesh Rat.natCast_nonneg))
  have old : CloseEdges I (run I A l).periods (completeTree I A l) (2 * error I.vertices.length η) := by
    intro u v e
    rw [h.tight e]
    grind
  have last : CloseEdges I (run I A l).periods (aligned I A l r) (2 * error I.vertices.length η) := by
    intro u v e
    rcases Wood.align_origin h e with later | ⟨earlier,_⟩
    · exact exchange_cost here pair start mesh cover later
    exact old earlier
  obtain ⟨size,rest⟩ := Wood.exchange_interpolation h start finish gap.low (blockList_ok h)
    fixed endTree (fun _ d => h.subtree d) (fun _ d => Wood.align_block h _ d) old last
    (complete_size I A gap.low) le a i j
  have size' := Nat.le_trans (Wood.align_size I (completeTree I A r) (run I A l).periods)
    (length_bound I A gap.low)
  exact ⟨Nat.le_trans size (Nat.mul_le_mul_right _ size'),rest⟩

theorem aligned_exact (I : Instance V) (start : A x = true) (pos : 0 ≤ l) (later : 0 ≤ r)
    (shared : ∀ ⦃D⦄, Block (run I A l).periods (run I A l).last D →
      Connected (completeTree I A r).graph full D) :
    alignedCredit I A l r =
      Wood.score I (completeTree I A r) (candidates (run I A l).periods) := by
  have h := (record I A pos).1
  have last := complete_tree I start later
  exact Wood.score_graph I (blockList_ok h).2 (h.safe start)
    (Wood.align_tree I start pos last).spanning (Wood.align_exact I start pos last shared)

end Orienteering.Growth.Param
