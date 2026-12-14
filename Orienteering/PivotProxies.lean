import Orienteering.PivotLinks

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

open Prune.Path
variable {S M : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}


namespace Pivot

open Cuts
variable {u : V} {vs ys : List V} {φ : Region V → Rat} {c : Rat}


theorem add_met (a : Sound I A s) (fixed : A v) (pos : 0 ≤ t) (vs : List V) :
    period s t (met (members (v::vs))) ≤ period s t (met (members vs)) + t := by
  have h : ∀ D, met (members (v::vs)) D ≤ met (members vs) D + atPoint v D := by
    intro D
    have pick : hits (members (v::vs)) D → D v ∨ hits (members vs) D := by
      rintro ⟨u,m,du⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact .inl du
      exact .inr ⟨_,m,du⟩
    unfold met atPoint
    split <;> split <;> split <;> grind
  have bound := period_le s pos h
  rw [period_add,vertex_period a,State.increase,if_pos (always_active a fixed)] at bound
  exact bound

/-- For each growth period retain only the representatives needed at
that time. Discarded representatives still have their cells covered. -/
theorem Links.proxies (p : Links I A H vs φ c) (stage : Stage I H fs s w)
    (a : Sound I A s) (pos : 0 ≤ t) :
    ∃ ys : List V,
      (∀ z ∈ vs, ∃ u ∈ ys, A u ∧ w.name z = w.name u) ∧
      (∀ z ∈ vs, ∀ r, s.cell r z → hits (members ys) (s.cell r) ∨ hits (onPath H) (s.cell r)) ∧
      2*period s t (met (members ys)) ≤ 2*t + period s t φ := by
  induction p with
  | start v pin =>
    refine ⟨[v],fun z m => ⟨v,.head _,pin,by rw [List.mem_singleton.mp m]⟩,
      fun z m r hz => .inl ⟨z,m,hz⟩,?_⟩
    have h := add_met a pin pos []
    have zero : period s t (met (members ([] : List V))) = 0 := by
      simp [period,met,hits,members,Rat.zero_mul,sum_zero]
    have nz := period_nn (g:=fun _ => 0) s pos (fun _ => Rat.le_refl)
    grind
  | @add v u y vs φ c tail prev same pin ih =>
    obtain ⟨ys,rep,cov,le⟩ := ih
    rw [period_add,period_link]
    by_cases eq : s.rep v = s.rep u
    · refine ⟨ys,List.forall_mem_cons.mpr ⟨?_,rep⟩,
        List.forall_mem_cons.mpr ⟨?_,cov⟩,?_⟩
      · obtain ⟨b,m,h,r⟩ := rep y prev
        exact ⟨_,m,h,(stage.cell eq).trans ((stage.virtual same).trans r)⟩
      · intro r h
        have mem : s.cell r u := eq.symm.trans h
        by_cases e : u = y
        · subst u; exact cov y prev r mem
        exact .inr ⟨_,Virtual.incident same e,mem⟩
      rw [edge_period a,if_pos eq]
      unfold link
      split <;> grind
    have add := add_met a pin pos ys
    have bound := link_active a pin pos eq
    refine ⟨v::ys,?_,?_,by grind⟩
    · rw [List.forall_mem_cons]
      refine ⟨⟨v,.head _,pin,rfl⟩,?_⟩
      intro z m
      obtain ⟨b,mb,h,r⟩ := rep z m
      exact ⟨b,.tail _ mb,h,r⟩
    rw [List.forall_mem_cons]
    refine ⟨fun _ h => .inl ⟨_,.head _,h⟩,?_⟩
    intro z m r h
    rcases cov z m r h with ⟨b,mb,hb⟩|hit
    · exact .inl ⟨b,.tail _ mb,hb⟩
    exact .inr hit


end Pivot
end
end Orienteering.Growth.Completion
