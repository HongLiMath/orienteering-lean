import Orienteering.GrowthIntegral
import Orienteering.RoutedPiece

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


open Prune.Path
variable {rows : V → List (Atom V)}

/-- The inequality before rounding or interpolation, including the slack
needed for the window calculation. The comparison may repeat vertices. -/
theorem Ledger.unadjusted (l : Ledger I A lam fs s rows) (h : History I A lam fs s)
    (conn : Connected (graph fs) full full) (x y : V) (zs : List V)
    (fixed : A x = true) (incl : ∀ z, A z = true → z ∈ route x y zs) :
    let xs := kept I fs
    let ds := I.vertices.flatMap rows
    cost I (surviving fs xs) ≤ length I x y zs +
      2 * lam * (value I xs - reward I x y zs) - slack I.d ds x y zs := by
  let X := vertices x y zs
  have spec := l.comparison h x y zs (List.nil_sublist _)
  have ends := l.endpoints h (D := X) (x := x) (y := y) (.head _)
    (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have timing := spec.endpoints_paid ends
  have equation := spec.spec.1
  obtain ⟨trace,stable⟩ := h.pruned
  have degrees := l.degree_bound h fixed conn trace stable
  have pay := ordinary_payment (F := members (kept I fs)) (l.allocation h (X := X) incl) (by
    intro w
    by_cases m : members (kept I fs) w
    · exact .inl m
    exact .inr (.inl (trace.cover trivial m)))
  dsimp only [X] at equation timing pay ⊢
  rw [Strip.same_value,Strip.actual]
  unfold members at pay degrees
  rw [Rat.mul_assoc 2 lam]
  grind

def treeSet (I : Instance V) (A : V → Bool) (lam : Rat) :=
  kept I (run I A lam).periods

def treeEdges (I : Instance V) (A : V → Bool) (lam : Rat) :=
  surviving (run I A lam).periods (treeSet I A lam)

theorem permanent_mem (I : Instance V) (pos : 0 ≤ lam) (fixed : A x = true) :
    x ∈ treeSet I A lam := by
  have h := (record I A pos).1
  exact h.pruned.1.root (h.safe fixed) trivial

theorem tree_bound (I : Instance V) (pos : 0 ≤ lam) (x y : V) (zs : List V)
    (fixed : A x = true) (incl : ∀ z, A z = true → z ∈ route x y zs) :
    cost I (treeEdges I A lam) ≤ length I x y zs +
      2 * lam * (value I (treeSet I A lam) - reward I x y zs) := by
  have h := (record I A pos).1
  obtain ⟨rows,l⟩ := h.ledger
  have exactBound := l.unadjusted h (spanning I pos fixed).2.1 x y zs fixed incl
  have slack := l.slack_nonneg h x y zs
  unfold treeEdges treeSet
  dsimp only at exactBound
  grind

end Orienteering.Growth
