import Orienteering.HybridPreserve

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

/-- Keep the two connected parts and join them by pq. -/
def replace (f : Wood V) (color : V → Bool) (p q : V) : Wood V :=
  ⟨f.name, (p,q) :: f.links.filter (fun e => color e.1 == color e.2)⟩

variable {color : V → Bool}

section
omit [DecidableEq V]

theorem replacement (tag : ∀ v, color v = true ↔ J v) :
    (replace f color p q).graph = relink f.graph J p q := by
  suffices eq : (replace f color p q).graph.edge = (relink f.graph J p q).edge by
    cases a : (replace f color p q).graph
    cases c : relink f.graph J p q
    rw [a,c] at eq
    simp_all
  funext u v
  simp only [replace,graph,List.mem_cons,List.mem_filter,Prod.mk.injEq,beq_iff_eq,relink]
  have same : color u = color v ↔ (J u ↔ J v) := by
    rw [← tag,← tag]; cases color u <;> cases color v <;> decide
  grind

theorem replace_size (tag : ∀ v, color v = true ↔ J v) (del : Exit f.graph full J i j) :
    (replace f color p q).links.length ≤ f.links.length := by
  let test := fun e : V × V => color e.1 == color e.2
  change (f.links.filter test).length + 1 ≤ f.links.length
  have ne : color i ≠ color j := fun eq => del.1.2.2.2.1 ((tag j).mp
    (eq ▸ (tag i).mpr del.1.2.2.1))
  have lt : (f.links.filter test).length ≠ f.links.length := by
    intro eq
    have all := List.length_filter_eq_length_iff.mp eq
    rcases del.1.2.2.2.2 with e | e
    · exact ne (beq_iff_eq.mp (all _ e))
    · exact ne (beq_iff_eq.mp (all _ e)).symm
  have := List.length_filter_le test f.links
  omega

theorem replace_distinct (old : NoRepeat f.links) (missing : ¬ f.graph.edge p q) :
    NoRepeat (replace f color p q).links := by
  refine List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ old⟩
  rintro ⟨u,v⟩ m
  have e : (u,v) ∈ f.links := (List.mem_filter.mp m).1
  simp only [graph] at missing
  grind

theorem Move.reverse {w : Wood V} (h : Move f w b q p) : Move f w b p q := by
  refine ⟨h.tree,w.graph.symm h.inserted,h.retain,?_,h.keep,h.size⟩
  intro u v e
  have := h.only e
  simp only [plus] at this ⊢
  grind

theorem replace_move (a : Tree f) (tag : ∀ v, color v = true ↔ J v)
    (del : Exit f.graph full J i j) (target : Exit b.graph full K p q)
    (cross : ¬ (K i ↔ K j)) (jp : J p) (jq : ¬ J q) (missing : ¬ f.graph.edge p q) :
    Move f (replace f color p q) b p q := by
  have ins : Exit (replace f color p q).graph full J p q := by
    rw [replacement tag]; exact relink_exit _ trivial trivial jp jq
  have same : InsideEq f.graph (replace f color p q).graph full J := by
    rw [replacement tag]; exact relink_inside _ _ jp jq
  have only : ∀ ⦃u v⦄, (replace f color p q).graph.edge u v → (plus f.graph p q).edge u v := by
    rw [replacement tag]
    intro u v uv
    rcases uv with ⟨_,e⟩ | e | e
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr e)
  refine ⟨⟨relink_forest a.acyclic ins same,
    relink_connected ⟨i,j,del⟩ a.spanning ins same,replace_distinct a.distinct missing,?_⟩,
    ins.1.2.2.2.2,?_,only,fun _ => preserve del ins same target cross,replace_size tag del⟩
  · intro u v uv
    rcases only uv with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact a.simple e
    · grind
    grind
  · intro u v uv goal
    have no : ¬ b.graph.edge i j := by
      intro e
      by_cases ki : K i
      · have kj : ¬ K j := fun kj => cross (iff_of_true ki kj)
        obtain ⟨rfl,rfl⟩ := target.2 i j ⟨trivial,trivial,ki,kj,e⟩
        exact missing del.1.2.2.2.2
      have kj := Classical.byContradiction fun kj => cross (iff_of_false ki kj)
      obtain ⟨rfl,rfl⟩ := target.2 j i ⟨trivial,trivial,kj,ki,b.graph.symm e⟩
      exact missing (f.graph.symm del.1.2.2.2.2)
    apply (same trivial trivial _).mp uv
    constructor
    · intro ju
      exact Classical.byContradiction fun jv => by
        obtain ⟨rfl,rfl⟩ := del.2 u v ⟨trivial,trivial,ju,jv,uv⟩
        contradiction
    · intro jv
      exact Classical.byContradiction fun ju => by
        obtain ⟨rfl,rfl⟩ := del.2 v u ⟨trivial,trivial,jv,ju,f.graph.symm uv⟩
        exact no (b.graph.symm goal)

end

end Wood

end Orienteering.Growth.Param
