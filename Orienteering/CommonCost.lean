import Orienteering.CommonSetup

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {ps qs : List (V → Bool)} {p : V → Bool} {a : V} {i j : Nat}

namespace Addition
variable (u : Addition I A l r η fs s us ps)

theorem degree (fixed : A x = true) (trace : Blocks u.hierarchy (graph fs) full M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (pt : Point u.hierarchy (graph fs) (graph fs) M (members xs) S v) :
    cost I (surviving fs xs) + 2 * chainPrice I us S v ≤ 2 * priceOn I us (members xs) := by
  let f : Wood V := ⟨s.rep,links fs⟩
  have edges := surviving_spec fs xs
  have hit : ∀ e ∈ surviving fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e m => ⟨(edges e m).1,(edges e m).2.1⟩
  have actual : ∀ e ∈ surviving fs xs, (graph fs).edge e.1 e.2 := fun e m => (edges e m).2.2
  unfold cost
  rw [← u.history.price_length actual]
  apply integrated_chain u.history u.ledger pt hit
  intro z m
  have old := group_selected (w := f) u.history fixed conn root u.history.norepeat m
  refine ⟨⟨old.nonempty,old.distinct,old.apart,old.blocks,
    fun D d => Or.inl (old.rules D d),old.edges,old.crossing,old.boundary⟩,?_⟩
  exact fun C mem => trace.connected (u.history.subtree (old.blocks C mem))

def budget (I : Instance V) (us : V → List (Atom V)) (fs : List (Frame V))
    (x y : V) (zs : List V) (η : Rat) :=
  surcharge I us fs x y zs + 4 * ((I.vertices.length : Rat) * charge I.vertices.length η)

theorem cost_bound (fixed : A x = true) (y : V) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (trace : Blocks u.hierarchy (graph fs) full M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (pt : Point u.hierarchy (graph fs) (graph fs) M (members xs) S v) :
    2 * cost I (surviving fs xs) ≤ 2 * length I x y zs +
      4 * l * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
        budget I us fs x y zs η := by
  have dual := (u.ledger.comparison u.history x y zs (List.nil_sublist _)).spec.1
  have deg := u.degree fixed trace conn root pt
  have pay := payment pt (u.allocation (X := vertices x y zs) incl) (by
    intro w
    by_cases hit : M w
    · exact .inl hit
    exact .inr (.inl (trace.cover trivial hit)))
  rw [Strip.actual,Rat.mul_assoc 4 l]
  unfold budget surcharge
  grind

include u in
theorem unchanged (v : Addition I A l r η fs s us qs) (fixed : A x = true)
    (same : ∀ D, Masks fs ps D ↔ Masks fs qs D) :
    let f : Wood V := ⟨s.rep,links fs⟩
    Wood.score I f (candidates fs ++ ps) = Wood.score I f (candidates fs ++ qs) := by
  let f : Wood V := ⟨s.rep,links fs⟩
  have d : Wood.Describes u.hierarchy (candidates fs ++ qs) :=
    fun D => (same D).trans (v.lists.2 D)
  obtain ⟨a,b⟩ := Wood.pruneTree_spec I f u.lists.2
  obtain ⟨c,e⟩ := Wood.pruneTree_spec I f d
  dsimp only
  rw [Wood.score_eq,Wood.score_eq,a.unique c u.whole trivial (u.safe fixed) b e]

end Addition

end

end Orienteering.Growth.Param
