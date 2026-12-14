import Orienteering.HybridBounds
import Orienteering.Interpolation

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

variable {ps : List (V → Bool)} {T : Hierarchy V}

/-- A finite list of the pruning rules. The binary refinement used in
the proof need not be supplied to the algorithm. -/
def Describes (T : Hierarchy V) (ps : List (V → Bool)) :=
  ∀ D, T.rule D ↔ ∃ p ∈ ps, D = accepts p

theorem boundary_iff {p : V → Bool} {xs : List V} :
    (x,y) ∈ boundaryList (f.links) xs p ↔ Cut f.graph (members xs) (accepts p) x y := by
  simp only [boundaryList,List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_map,
    Cut,Wood.graph,accepts,members]
  have eq : (∃ e ∈ f.links, Prod.swap e = (x,y)) ↔ (y,x) ∈ f.links := by
    constructor
    · rintro ⟨⟨a,b⟩,m,e⟩; simp at e; grind
    intro m; exact ⟨(y,x),m,rfl⟩
  rw [eq]
  grind

theorem eligible_iff {p : V → Bool} {xs : List V} :
    eligible (f.links) xs p = true ↔ Leaf f.graph (members xs) (accepts p) := by
  rw [eligible,alone_iff]
  constructor
  · rintro ⟨⟨x,y⟩,m,h⟩
    refine ⟨x,y,boundary_iff.mp m,fun a b cut => ?_⟩
    exact Prod.mk.inj (h (a,b) (boundary_iff.mpr cut))
  · rintro ⟨x,y,m,h⟩
    refine ⟨(x,y),boundary_iff.mpr m,?_⟩
    rintro ⟨a,b⟩ mab
    exact Prod.ext (h a b (boundary_iff.mp mab)).1 (h a b (boundary_iff.mp mab)).2

theorem sweep_spec (f : Wood V) (rules : Describes T ps) {xs : List V} {n : Nat} (fuel : xs.length ≤ n) :
    let F := members (sweep f.links ps xs n)
    Blocks T f.graph (members xs) F ∧ Stable T f.graph F := by
  induction n generalizing xs with
  | zero =>
    refine ⟨.stop _,?_⟩
    rintro C _ ⟨x,y,cut,_⟩
    have m : x ∈ xs := cut.1
    have := List.length_pos_of_mem m
    omega
  | succ n ih =>
    simp only [sweep]
    split
    · next eq =>
      refine ⟨.stop _,?_⟩
      intro C rule leaf
      obtain ⟨p,m,rfl⟩ := (rules _).mp rule
      have inside := List.mem_filter.mpr ⟨m,eligible_iff.mpr leaf⟩
      simp [eq] at inside
    · next p bs eq =>
      have m : p ∈ ps.filter (eligible f.links xs) := eq.symm ▸ List.Mem.head _
      obtain ⟨rule,chosen⟩ := List.mem_filter.mp m
      have leaf := eligible_iff.mp chosen
      obtain ⟨x,y,ex⟩ := leaf
      have px : p x = true := ex.1.2.2.1
      have lt : (xs.filter (fun z => !p z)).length < xs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,ex.1.1,by simp [px]⟩
      obtain ⟨later,done⟩ := ih (xs := xs.filter (fun z => !p z)) (by omega)
      have sub : members (xs.filter (fun z => !p z)) = rest (members xs) (accepts p) := by
        funext v; simp [members,rest,accepts]
      rw [sub] at later
      exact ⟨.cut ((rules _).mpr ⟨p,rule,rfl⟩) ⟨x,y,ex⟩ later,done⟩


def pruneTree (I : Instance V) (ps : List (V → Bool)) (f : Wood V) :=
  members (sweep f.links ps I.vertices I.vertices.length)

theorem pruneTree_spec (I : Instance V) (f : Wood V) (rules : Describes T ps) :
    Blocks T f.graph full (pruneTree I ps f) ∧ Stable T f.graph (pruneTree I ps f) := by
  have a := sweep_spec f rules (Nat.le_refl I.vertices.length)
  have eq : members I.vertices = full := by
    funext x; exact propext (iff_of_true (I.complete x) trivial)
  dsimp only at a
  rw [eq] at a
  exact a

end Wood

end Orienteering.Growth.Param
