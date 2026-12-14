import Orienteering.HybridPath

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

variable {w : Wood V} {vs : List (Wood V)}

structure Between (f b w : Wood V) : Prop where
  tree : Tree w
  size : w.links.length ≤ f.links.length
  origin : ∀ ⦃i j⦄, w.graph.edge i j → f.graph.edge i j ∨ b.graph.edge i j
  common : ∀ ⦃i j⦄, f.graph.edge i j → b.graph.edge i j → w.graph.edge i j
  block : ∀ ⦃D⦄, Connected f.graph full D → Connected b.graph full D → Connected w.graph full D

section
omit [DecidableEq V]

theorem Path.between (h : Path b f vs) (a : Tree f) (m : w ∈ f :: vs) :
    Between f b w := by
  induction h with
  | finish =>
    simp only [List.mem_singleton] at m
    subst w
    exact ⟨a,Nat.le_refl _,fun _ _ e => .inl e,fun _ _ e _ => e,fun _ h _ => h⟩
  | @next f r p q ls edge mv _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a,Nat.le_refl _,fun _ _ e => .inl e,fun _ _ e _ => e,fun _ h _ => h⟩
    have v := ih mv.tree m
    refine ⟨v.tree,Nat.le_trans v.size mv.size,?_,fun _ _ e t => v.common (mv.retain e t) t,
      fun _ d c => v.block (mv.keep d c) c⟩
    intro i j e
    rcases v.origin e with old | goal
    · rcases mv.only old with first | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl first
      · exact .inr edge
      exact .inr (b.graph.symm edge)
    exact .inr goal

end

theorem transition (I : Instance V) (a : Tree f) (k : Tree b) :
    Path b f (exchanges I f b) ∧ (exchanges I f b).length = b.links.length ∧
    ∀ w ∈ f :: exchanges I f b, Between f b w :=
  ⟨exchange_path I a k,visit_length ..,fun _ m => (exchange_path I a k).between a m⟩

end Wood

end Orienteering.Growth.Param
