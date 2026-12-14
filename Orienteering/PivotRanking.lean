import Orienteering.PivotProxies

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

theorem proxies_rank (pins : ∀ ⦃v⦄, A v = true → v ∈ xs) (a : Sound I A q) (r : Stage I H fs q w)
    (paths : Anchored I A H vs)
    (rep : ∀ z ∈ vs, ∃ u ∈ anchors, A u ∧ w.name z = w.name u) :
    Represents w (members xs) (((counted q H anchors (members xs)) ++
      idle q H (members xs)).map (liftCell w)) := by
  let cs := counted q H anchors (members xs) ++ idle q H (members xs)
  constructor
  · intro D m
    obtain ⟨C,mc,rfl⟩ := List.mem_map.mp m
    have sub : cs.Sublist (groups q (members xs) true ++ groups q (members xs) false) :=
      List.Sublist.append List.filter_sublist List.filter_sublist
    obtain ⟨u,_,_,rfl⟩ := in_partition.mp (sub.subset mc)
    exact ⟨u,lifted r u⟩
  intro v mv
  by_cases touched : hits (onPath H) (q.cell v)
  · obtain ⟨u,used,eq⟩ := touched
    obtain ⟨b,mb,_,conn⟩ := paths u used
    obtain ⟨z,mz,az,later⟩ := rep b mb
    have rep : q.cell z ∈ cs := by
      apply List.mem_append.mpr
      exact .inl (List.mem_filter.mpr ⟨live_cell a (F := members xs) (pins az) az,
        decide_eq_true fun disc => disc.2 ⟨z,mz,rfl⟩⟩)
    exact ⟨_,List.mem_map.mpr ⟨q.cell z,rep,rfl⟩,z,rfl,(r.cell eq).symm.trans ((r.virtual conn).trans later)⟩
  have rep : q.cell v ∈ cs := by
    apply List.mem_append.mpr
    rcases List.mem_append.mp (covers a mv) with m | m
    · exact .inl (List.mem_filter.mpr ⟨m,decide_eq_true fun disc => touched disc.1⟩)
    exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true touched⟩)
  exact ⟨_,List.mem_map.mpr ⟨q.cell v,rep,rfl⟩,v,rfl,rfl⟩


theorem preserved (H : Pairs V) (s : State V) (pos : 0 ≤ t)
    (cover : ∀ z ∈ vs, ∀ r, s.cell r z → hits (members ys) (s.cell r) ∨ hits (onPath H) (s.cell r)) :
    period s t (unit H vs) + period s t (met (members vs)) ≤
      period s t (unit H ys) + period s t (met (members ys)) := by
  rw [← period_add,← period_add]
  apply sum_le
  intro r _
  refine Rat.mul_le_mul_of_nonneg_right ?_ (by unfold State.increase; split <;> grind)
  have trans : hits (members vs) (s.cell r) →
      hits (members ys) (s.cell r) ∨ hits (onPath H) (s.cell r) :=
    fun ⟨_,m,e⟩ => cover _ m _ e
  simp only [unit,credit,met]
  split <;> split <;> split <;> split <;> grind


end Pivot
end
end Orienteering.Growth.Completion
