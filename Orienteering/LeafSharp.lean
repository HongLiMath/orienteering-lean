import Orienteering.LeafCatalog

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

/-- The remaining cost after the next leaf is paid for. This expression
includes the slack of the whole comparison path. -/
def surcharge (I : Instance V) (rows : V → List (Atom V)) (fs : List (Frame V))
    (x y : V) (zs : List V) :=
  let ds := I.vertices.flatMap rows
  4 * total (common (vertices x y zs)) ds + 2 * prices fs (across x y) -
    2 * slack I.d ds x y zs

theorem sharp (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true) (y : V) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (trace : Blocks h.hierarchy (graph fs) full M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (p : Point h.hierarchy (graph fs) (graph fs) M (members xs) S v) :
    2 * cost I (surviving fs xs) ≤ 2 * length I x y zs +
      4 * lam * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
        surcharge I rows fs x y zs := by
  have dual := (l.comparison h x y zs (List.nil_sublist _)).spec.1
  have deg := charge_same h l fixed trace conn root p
  have pay := payment p (l.allocation h (X := vertices x y zs) incl) (by
    intro w
    by_cases hit : M w
    · exact .inl hit
    exact .inr (.inl (trace.cover trivial hit)))
  rw [Strip.actual,Rat.mul_assoc 4 lam]
  unfold surcharge
  grind

omit [DecidableEq V] in
theorem trace_bridge {P : Region V → V → Prop} {Z : Region V} {vs : List (Region V × V)}
    (h : Trace P M Z vs) (I : Instance V) (slot : Slot V) (c δ : Rat)
    (localBound : ∀ z ∈ vs, ∃ e ∈ slot.menu, rewardSet I z.1 ≤ e.credit ∧
      e.cost ≤ slot.base + c * (rewardSet I (rest z.1 (one z.2)) - slot.target) + δ) :
    Bridge slot c δ (rewardSet I Z) (rewardSet I M) := by
  induction h with
  | stop => exact .stop _
  | del _ _ _ ih =>
    obtain ⟨e,mem,credit,cost⟩ := localBound _ (.head _)
    exact (ih (fun z m => localBound z (.tail _ m))).append
      (.jump e mem credit cost (.stop _))

end

section
variable {V : Type} [DecidableEq V]

def ruleMenu (I : Instance V) (fs : List (Frame V)) (s : State V) (p : V → Bool)
    (a x y : V) (i j : Nat) :=
  Wood.menu I ⟨s.rep,links fs⟩ a x y i j (without I fs p) (restoreList I fs s p)

end

end Orienteering.Growth.Param
