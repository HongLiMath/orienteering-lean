import Orienteering.Incidence

namespace Orienteering.Prune
variable {V : Type} {G E : Graph V} {T : Hierarchy V} {F U J A S : Region V}
    {cs ac idle : Cells V} {es : Pairs V} {v : V}

open Classical in
noncomputable def chainUnit (ac : Cells V) (v : V) (S : Region V) :=
  if ∃ D ∈ ac, D v ∧ Sub D S then 1 else (0 : Nat)

/-- The occupied cells of the current partition, and the crossing
edges of the selected tree. -/
structure Partition (T : Hierarchy V) (G : Graph V) (F : Region V)
    (ac idle : Cells V) (es : Pairs V) : Prop where
  nonempty : ac ++ idle ≠ []
  distinct : (ac ++ idle).Nodup
  apart : Apart (ac ++ idle)
  blocks : ∀ D ∈ ac ++ idle, T.block D
  rules : ∀ D ∈ idle, T.rule D
  edges : NoRepeat es
  crossing : ∀ e ∈ es, Cross G F (ac ++ idle) e
  boundary : ∀ D ∈ idle, Boundary G F es D

/-- The quotient is a tree. A possible degree-one inactive cell is
incompatible with the chain being active. -/
theorem tree_degree {start : Region V} (tree : Forest G F)
    (pick : AtLeaf T G start F S v) (part : Partition T G F ac idle es)
    (conn : ∀ D ∈ ac ++ idle, Connected G F D) :
    mass es ac + 2 * chainUnit ac v S ≤ 2 * ac.length := by
  have rank := forest_rank tree part.nonempty part.apart conn part.edges part.crossing
  have total := mass_le (es := es) part.distinct part.apart
  rw [mass_append] at total
  rw [List.length_append] at rank
  have marks : ∀ D ∈ idle, Leaf G F D → D v := fun _ d => pick.allMarks (part.rules _ d)
  obtain ⟨_,nd,dis⟩ := List.nodup_append.mp part.distinct
  unfold chainUnit
  split
  · rename_i active
    obtain ⟨A,a,av,_⟩ := active
    have fullIdle : 2 * idle.length ≤ mass es idle := by
      apply twice
      intro D d
      apply Nat.le_of_not_lt
      intro low
      exact part.apart (List.mem_append.mpr (.inl a)) (List.mem_append.mpr (.inr d))
        (dis A a D d) av (marks _ d ((part.boundary D d).only low))
    omega
  · have idleBound := idle_mass nd
      (fun _ _ a b => part.apart (List.mem_append.mpr (.inr a))
        (List.mem_append.mpr (.inr b))) part.boundary marks
    omega

/-- Appendix B.3 including the possible cycle. A disconnected cell
strictly contains the current deletion block. Consequently it is the
only possible split cell, has degree at least two, and prevents the
active chain from earning any charge at this time. -/
theorem exchange_degree (ref : Leaf E U J) (same : InsideEq E G U J)
    (tree : Forest G U) (conn : Connected G U full) (kept : Inherited G U F)
    (pick : AtLeaf T G U F S v) (span : Spanning T E U J F S)
    (part : Partition T G F ac idle es)
    (compat : ∀ D ∈ ac ++ idle, Connected E U D) :
    mass es ac + 2 * chainUnit ac v S ≤ 2 * ac.length := by
  classical
  have ft := tree.restrict kept.1
  by_cases all : ∀ D ∈ ac ++ idle, Connected G F D
  · exact tree_degree ft pick part all
  have bad : ∃ D ∈ ac ++ idle, ¬ Connected G F D := by
    apply Classical.byContradiction
    intro none
    exact all (fun d m => Classical.byContradiction (fun h => none ⟨d,m,h⟩))
  obtain ⟨D,d,broken⟩ := bad
  have contains : ∀ C ∈ ac ++ idle, ¬ Connected G F C → Sub S C ∧ ¬ Sub C S := by
    intro C c h
    obtain ⟨left,right⟩ := disconnected_spans ref same kept (compat C c) h
    exact span (part.blocks C c) (compat C c) left right
  have dv := (contains D d broken).1 pick.inside
  have equal : ∀ C ∈ ac ++ idle, C v → C = D := by
    intro C c cv
    exact Classical.byContradiction (fun ne => part.apart c d ne cv dv)
  have others : ∀ C ∈ ac ++ idle, C ≠ D → Connected G F C := by
    intro C c ne
    exact Classical.byContradiction (fun nc => ne (equal C c ((contains C c nc).1 pick.inside)))
  obtain ⟨left,right⟩ := parts_connected ref same kept (compat D d)
  have rank := one_split ft part.distinct part.apart d others left right part.edges part.crossing
  have total := mass_le (es := es) part.distinct part.apart
  rw [mass_append] at total
  rw [List.length_append] at rank
  have lower : 2 * idle.length ≤ mass es idle := by
    apply twice
    intro B b
    apply Nat.le_of_not_lt
    intro low
    have leaf := (part.boundary B b).only low
    have eq := equal B (List.mem_append.mpr (.inr b)) (pick.allMarks (part.rules B b) leaf)
    obtain ⟨p,q,exit⟩ := leaf
    exact broken (eq ▸ exit.connected (kept.2 _ conn))
  have zero : chainUnit ac v S = 0 := by
    unfold chainUnit
    apply if_neg
    rintro ⟨B,b,bv,sub⟩
    have eq := equal B (List.mem_append.mpr (.inl b)) bv
    exact (contains D d broken).2 (eq ▸ sub)
  omega

end Orienteering.Prune
