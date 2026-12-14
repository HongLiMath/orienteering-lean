import Orienteering.SideIntegral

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

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}

variable {ps qs : List (V → Bool)} {p : V → Bool} {μ fee : Rat}

open Addition (Masks)


/-- Extra rules on one endpoint tree can either be saturated blocks
or branches disjoint from X. This covers both kinds of expansion. -/
structure Side (I : Instance V) (A : V → Bool) (l μ fee ε : Rat) (n : Nat)
    (fs : List (Frame V)) (s : State V) (us : V → List (Atom V))
    (H : Region V → Prop) (X B : Region V) (ps : List (V → Bool)) : Prop where
  hist : History I A l fs s
  paid : Ledger I A l fs s us
  bound : (links fs).length ≤ n
  cut : Truncation H X B
  nonneg : 0 ≤ ε
  loss : total (measured (lost H) us) I.vertices ≤ ε
  ok : ∀ ⦃D⦄, Masks fs ps D → Block fs s D
  safe : ∀ ⦃D⦄, Masks fs ps D → ∀ ⦃v⦄, A v = true → ¬ D v
  alloc : Allocation I (changeRules hist.hierarchy (Masks fs ps) ok) X us μ fee

namespace Side
variable (u : Side I A l μ fee ε n fs s us H X B ps)

def hierarchy (u : Side I A l μ fee ε n fs s us H X B ps) : Hierarchy V :=
  changeRules u.hist.hierarchy (Masks fs ps) u.ok

theorem lists : Wood.Lists u.hierarchy (blockList I fs s) (candidates fs ++ ps) := by
  refine ⟨(blockList_ok u.hist).1,?_⟩
  intro D
  change Masks fs ps D ↔ _
  rw [Masks,rules_iff]
  simp only [List.mem_append]
  grind

theorem avoid (fixed : A x = true) : Safe u.hierarchy x := fun _ d => u.safe d fixed

include u in
theorem restrict (sub : qs ⊆ ps) : Side I A l μ fee ε n fs s us H X B qs := by
  have le : ∀ ⦃D⦄, Masks fs qs D → Masks fs ps D := by
    rintro D (d | ⟨p,m,rfl⟩)
    · exact Or.inl d
    exact Or.inr ⟨p,sub m,rfl⟩
  refine ⟨u.hist,u.paid,u.bound,u.cut,u.nonneg,u.loss,fun _ d => u.ok (le d),
    fun _ d => u.safe (le d),?_⟩
  exact ⟨u.alloc.error,u.alloc.owner,u.alloc.cap,fun _ d => u.alloc.rule (le d)⟩

def price (I : Instance V) (us : V → List (Atom V)) (fs : List (Frame V))
    (x y : V) (zs : List V) (fee ε : Rat) (n : Nat) :=
  2 * prices fs (across x y) - 2 * slack I.d (I.vertices.flatMap us) x y zs +
    4 * ((I.vertices.length : Rat) * fee) + 4 * ((n : Rat) + 1)*ε

theorem cost_bound (fixed : A x = true) (y : V) (zs : List V)
    (eq : X = vertices x y zs) (small : Block fs s C)
    (holds : Prune.Sub X C) (sub : Prune.Sub C B)
    (trace : Blocks u.hierarchy (graph fs) C M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (pt : Point u.hierarchy (graph fs) (graph fs) M (members xs) S v) :
    2 * cost I (surviving fs xs) ≤ 2 * length I x y zs +
      4 * μ * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      price I us fs x y zs fee ε n := by
  subst X
  have dual := (u.paid.comparison u.hist x y zs (List.nil_sublist _)).spec.1
  have card : (surviving fs xs).length ≤ n := Nat.le_trans (List.length_filter_le _ _) u.bound
  have hx : vertices x y zs x := .head _
  have deg := side_integral u.hist u.paid fixed hx u.cut small sub (u.avoid fixed)
    (fun _ t => t) (fun _ t => Or.inl t) trace conn root card u.loss pt
  have pay := local_payment (T := u.hierarchy) u.alloc small holds hx (u.avoid fixed) trace pt
  have actual : ∀ e ∈ surviving fs xs, (graph fs).edge e.1 e.2 :=
    fun e m => (surviving_spec fs xs e m).2.2
  unfold cost
  rw [← u.hist.price_length actual,Strip.actual,Rat.mul_assoc 4 μ]
  unfold price
  grind

end Side

end

end Orienteering.Growth.Param
