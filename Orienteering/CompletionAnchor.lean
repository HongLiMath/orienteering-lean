import Orienteering.CompletionTree
import Orienteering.ExtractTrail

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

theorem along (I : Instance V) (walk : Discount.Trail x y es)
    (sub : ∀ e ∈ es, e ∈ H) (on : onPath es z) :
    (seed I H).name z = (seed I H).name x := by
  induction walk with
  | nil => obtain ⟨_,m,_⟩ := on; contradiction
  | @cons v x y es tail ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp sub
    have same : (seed I H).name x = (seed I H).name v :=
      Wood.scan_covers I (Wood.empty V) first
    obtain ⟨e,m,side⟩ := on
    rcases List.mem_cons.mp m with rfl | m
    · rcases side with rfl | rfl
      · rfl
      exact same.symm
    exact (ih rest ⟨_,m,side⟩).trans same.symm

/-- A single permanent vertex represents an entire path in every
prefix of the completed forest. Different paths may share it. -/
def Anchored (I : Instance V) (A : V → Bool) (H : Pairs V) (anchors : List V) :=
  ∀ v, onPath H v → ∃ r ∈ anchors, A r = true ∧ (seed I H).name v = (seed I H).name r

theorem anchored (I : Instance V) {trips : List (Discount.Trip V)}
    (tr : ∀ a ∈ trips, A a.src ∧ A a.dst ∧ Discount.Trail a.src a.dst a.arcs) :
    Anchored I A (Discount.arcs trips) (trips.map Discount.Trip.src) := by
  rintro v ⟨e,m,side⟩
  obtain ⟨a,ma,ea⟩ := List.mem_flatMap.mp m
  obtain ⟨l,_,walk⟩ := tr a ma
  exact ⟨_,List.mem_map.mpr ⟨a,ma,rfl⟩,l,
    along I walk (fun b mb => List.mem_flatMap.mpr ⟨a,ma,mb⟩) ⟨e,ea,side⟩⟩

theorem prefix_history (h : History I A lam fs s) {d : Frame V} (m : d ∈ fs) :
    ∃ pre post, fs = pre ++ post ∧ History I A lam pre d.before := by
  induction h with
  | beginRun => contradiction
  | @event fs q o prev _ ih =>
    rcases List.mem_append.mp m with old | last
    · obtain ⟨pre,post,eq,hp⟩ := ih old
      exact ⟨pre,post ++ [⟨q,o⟩],by rw [eq,List.append_assoc],hp⟩
    have eq := List.eq_of_mem_singleton last
    subst d
    exact ⟨fs,_,rfl,prev⟩

end Orienteering.Growth.Completion
