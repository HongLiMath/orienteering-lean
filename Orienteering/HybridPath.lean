import Orienteering.HybridStep

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

def visit (I : Instance V) (b f : Wood V) : Pairs V → List (Wood V)
  | [] => []
  | (p,q) :: es =>
    let h := insert I f b p q
    h :: visit I b h es

def exchanges (I : Instance V) (f b : Wood V) := visit I b f b.links

theorem visit_length (I : Instance V) (b f : Wood V) (es : Pairs V) :
    (visit I b f es).length = es.length := by
  induction es generalizing f with
  | nil => rfl
  | cons e _ ih => obtain ⟨p,q⟩ := e; simp [visit,ih]

/-- The last graph is the target, allowing a different order and
orientation of the edges. The head tree is stored separately. -/
inductive Path (b : Wood V) : Wood V → List (Wood V) → Prop
  | finish {f} : Tree f → f.graph = b.graph → Path b f []
  | next {f w p q tail} : b.graph.edge p q → Move f w b p q →
      Path b w tail → Path b f (w :: tail)

theorem Tree.unique (a : Tree f) (k : Tree b) (I : Instance V)
    (contains : ∀ ⦃i j⦄, b.graph.edge i j → f.graph.edge i j) :
    f.graph = b.graph := by
  suffices same : f.graph.edge = b.graph.edge by
    cases x : f.graph
    cases y : b.graph
    rw [x,y] at same
    simp_all
  funext i j
  apply propext
  refine ⟨fun ij => ?_,fun e => contains e⟩
  have c := a.cut I ij
  obtain ⟨p,q,⟨_,_,jp,jq,pq⟩,_⟩ := k.spanning _ i j trivial trivial trivial trivial
    c.1.2.2.1 c.1.2.2.2.1
  obtain ⟨rfl,rfl⟩ := c.2 p q ⟨trivial,trivial,jp,jq,contains pq⟩
  exact pq

theorem visit_path (I : Instance V) (a : Tree f) (k : Tree b) (es : Pairs V)
    (dest : ∀ e ∈ es, b.graph.edge e.1 e.2)
    (missing : ∀ e ∈ b.links, f.graph.edge e.1 e.2 ∨ e ∈ es) :
    Path b f (visit I b f es) := by
  induction es generalizing f with
  | nil =>
    have contains : ∀ ⦃i j⦄, b.graph.edge i j → f.graph.edge i j := by
      intro i j e
      rcases e with m | m
      · exact (missing _ m).resolve_right (by simp)
      exact f.graph.symm ((missing _ m).resolve_right (by simp))
    exact .finish a (a.unique k I contains)
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    have edge := dest (p,q) (.head _)
    have mv := insert_move a k I edge
    refine .next edge mv (ih mv.tree (fun e m => dest e (.tail _ m)) ?_)
    intro e m
    rcases missing e m with old | m'
    · exact .inl (mv.retain old (.inl m))
    rcases List.mem_cons.mp m' with eq | tail
    · subst e; exact .inl mv.inserted
    exact .inr tail

theorem exchange_path (I : Instance V) (a : Tree f) (k : Tree b) :
    Path b f (exchanges I f b) :=
  visit_path I a k _ (fun _ e => .inl e) (fun _ e => .inr e)

end Wood

end Orienteering.Growth.Param
