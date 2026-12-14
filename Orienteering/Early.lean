import Orienteering.Sequence

/-! Early times in Appendix C. There may be two exceptional inactive
cells, the one containing the next leaf and the one protected during
a path change. At most one group can be split into two connected sets. -/
namespace Orienteering.Prune
variable {V : Type} {G E : Graph V} {T : Hierarchy V} {M F S : Region V}
    {v w : V} {ac idle : Cells V} {es : Pairs V}

theorem two_marks (nd : idle.Nodup) (apart : Apart idle)
    (bd : ∀ D ∈ idle, Boundary G F es D)
    (mark : ∀ D ∈ idle, Leaf G F D → D v ∨ D w) :
    2 * idle.length ≤ mass es idle + 2 := by
  induction idle with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨b,bs⟩ := List.forall_mem_cons.mp bd
    obtain ⟨m,ms⟩ := List.forall_mem_cons.mp mark
    have ap : Apart cs := fun _ _ a d => apart (.tail _ a) (.tail _ d)
    rw [List.length_cons,mass]
    by_cases low : deg es c < 2
    · have dis : ∀ D ∈ cs, Away c D := by
        intro D d
        exact apart (.head _) (.tail _ d) (fun eq => notin (eq.symm ▸ d))
      have one : 2 * cs.length ≤ mass es cs + 1 := by
        rcases m (b.only low) with cv | cw
        · exact idle_mass (v := w) nd' ap bs (fun D d l =>
            (ms D d l).resolve_left (dis D d cv))
        · exact idle_mass (v := v) nd' ap bs (fun D d l =>
            (ms D d l).resolve_right (dis D d cw))
      have := b.lower
      omega
    · have := ih nd' ap bs ms
      omega

structure EarlyGroups (T : Hierarchy V) (G : Graph V) (F : Region V)
    (w : V) (ac idle : Cells V) (es : Pairs V) : Prop where
  forest : Forest G F
  nonempty : ac ++ idle ≠ []
  distinct : (ac ++ idle).Nodup
  apart : Apart (ac ++ idle)
  rules : ∀ D ∈ idle, T.rule D ∨ D w
  edges : NoRepeat es
  crossing : ∀ e ∈ es, Cross G F (ac ++ idle) e
  boundary : ∀ D ∈ idle, Boundary G F es D
  groups : (∀ D ∈ ac ++ idle, Connected G F D) ∨
    ∃ D ∈ ac ++ idle, (∀ C ∈ ac ++ idle, C ≠ D → Connected G F C) ∧
      ∃ J, Connected G F (both D J) ∧ Connected G F (rest D J)

theorem early_degree (pt : Point T E G M F S v) (group : EarlyGroups T G F w ac idle es) :
    mass es ac ≤ 2 * ac.length + 2 := by
  have rank : es.length ≤ (ac ++ idle).length := by
    rcases group.groups with conn | ⟨D,d,other,J,l,r⟩
    · have := forest_rank group.forest group.nonempty group.apart conn group.edges group.crossing
      omega
    · exact one_split group.forest group.distinct group.apart d other l r group.edges group.crossing
  have upper := mass_le (es := es) group.distinct group.apart
  rw [mass_append] at upper
  rw [List.length_append] at rank
  have nd := (List.nodup_append.mp group.distinct).2.1
  have dis : Apart idle := fun _ _ a b => group.apart (List.mem_append.mpr (.inr a))
    (List.mem_append.mpr (.inr b))
  have lower : 2*idle.length ≤ mass es idle + 2 := by
    apply two_marks (v := v) (w := w) nd dis group.boundary
    intro D d leaf
    rcases group.rules D d with r | dw
    · exact .inl (pt.allMarks r leaf)
    · exact .inr dw
  omega

end Orienteering.Prune
