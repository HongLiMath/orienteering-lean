import Orienteering.VirtualTransfer

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}


theorem later (I : Instance V) (s : State V) (n : Nat) :
    ∀ d ∈ (simulate I s n).periods, ∀ ⦃u v⦄, s.rep u = s.rep v → d.before.rep u = d.before.rep v := by
  induction n generalizing s with
  | zero => simp [simulate]
  | succ n ih =>
    rw [simulate]
    split
    · simp
    next o _ =>
      intro d m u v e
      rcases List.mem_cons.mp m with rfl | m
      · exact e
      exact ih _ d m (coarser I s o e)

theorem prefix_probe (h : History I A lam fs s) (pos : 0 ≤ t) (n : Nat) :
    ∃ pre post q, (simulate I s n).periods = pre ++ post ∧
      History I A lam (fs ++ pre) q ∧ q.rep = (probe I s t n).rep ∧ time pre ≤ t ∧
      ∀ d ∈ post, ∀ ⦃u v⦄, q.rep u = q.rep v → d.before.rep u = d.before.rep v := by
  induction n generalizing s fs t with
  | zero => exact ⟨[],[],s,rfl,by simpa using h,rfl,pos,by simp⟩
  | succ n ih =>
    cases e : next I s with
    | none =>
      exact ⟨[],_,s,rfl,by simpa using h,by rw [probe,e]; rfl,pos,later I s _⟩
    | some o =>
      by_cases le : o.1 ≤ t
      · obtain ⟨a,b,q,eq,c,r,l,m⟩ := ih (h.event e) (show 0 ≤ t-o.1 by grind)
        refine ⟨⟨s,o⟩::a,b,q,?_,?_,?_,?_,m⟩
        · rw [simulate,e]; simp [eq]
        · simpa only [List.append_assoc,List.singleton_append] using c
        · simpa only [probe,e,if_pos le] using r
        change o.1 + time a ≤ t
        grind
      exact ⟨[],_,s,rfl,by simpa using h,by simp only [probe,e,if_neg le]; rfl,pos,later I s _⟩

theorem sample_split (I : Instance V) (A : V → Bool) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) :
    ∃ pre post q, (run I A lam).periods = pre ++ post ∧ History I A lam pre q ∧
      q.rep = (sample I A lam t).rep ∧ time pre ≤ t ∧
      ∀ d ∈ post, ∀ ⦃u v⦄, q.rep u = q.rep v → d.before.rep u = d.before.rep v :=
  prefix_probe (.beginRun nonneg) pos (3 * I.vertices.length)


end Virtual

end Orienteering.Growth.Completion
