import Orienteering.CompletionRank

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

/-- Only the blocks meeting a representative are reserved. A path can
visit many other active blocks in its component. -/
def credit (H : Pairs V) (anchors : List V) (D : Region V) :=
  hits (onPath H) D ∧ ¬ hits (members anchors) D

def counted (q : State V) (H : Pairs V) (anchors : List V) (F : Region V) :=
  (groups q F true).filter fun D => decide (¬ credit H anchors D)

theorem live_cell (a : Sound I A q) (mem : F x) (fixed : A x = true) :
    q.cell x ∈ groups q F true := by
  have m := a.listed x
  have rep := a.root _ m
  have alive := always_active a fixed
  have eq : q.cell x = q.cell (q.rep x) := by funext v; simp only [State.cell,rep]
  exact in_groups.mpr ⟨_,m,⟨x,mem,Eq.symm rep⟩,by simp [State.active,rep]; exact alive,eq⟩

theorem representatives (pins : ∀ ⦃v⦄, A v = true → v ∈ xs) (a : Sound I A q) (r : Stage I H fs q w)
    (paths : Anchored I A H anchors) :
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
    obtain ⟨z,mz,az,conn⟩ := paths u used
    have rep : q.cell z ∈ cs := by
      apply List.mem_append.mpr
      exact .inl (List.mem_filter.mpr ⟨live_cell a (F := members xs) (pins az) az,
        decide_eq_true fun disc => disc.2 ⟨z,mz,rfl⟩⟩)
    exact ⟨_,List.mem_map.mpr ⟨q.cell z,rep,rfl⟩,z,rfl,(r.cell eq).symm.trans (r.virtual conn)⟩
  have rep : q.cell v ∈ cs := by
    apply List.mem_append.mpr
    rcases List.mem_append.mp (covers a mv) with m | m
    · exact .inl (List.mem_filter.mpr ⟨m,decide_eq_true fun disc => touched disc.1⟩)
    exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true touched⟩)
  exact ⟨_,List.mem_map.mpr ⟨q.cell v,rep,rfl⟩,v,rfl,rfl⟩

theorem degree (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) + 2 ≤
      2 * (counted d.before H anchors (members xs)).length := by
  obtain ⟨w,r⟩ := stage h H m
  have size := rank (fun _ a => p.cuts.connected a) (p.fixed fixed) r
    (representatives (fun _ m => p.fixed m) (h.snapshot m).sound r paths)
  rw [List.length_map,List.length_append] at size
  have ub := incidence p fixed span m
  dsimp only at ub
  omega

end

end Orienteering.Growth.Completion
