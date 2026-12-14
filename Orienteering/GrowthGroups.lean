import Orienteering.GrowthSnapshot

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


variable {q : State V} {F : Region V} {f : Frame V} {xs : List V}

theorem crossing_iff {u v : V} :
    (u,v) ∈ crossing q (surviving fs xs) ↔
      (u,v) ∈ links fs ∧ u ∈ xs ∧ v ∈ xs ∧ q.rep u ≠ q.rep v := by
  simp only [crossing,surviving,List.mem_filter,decide_eq_true_eq]
  grind

theorem cross_actual (a : Sound I A q) {e : V × V}
    (m : e ∈ crossing q (surviving fs xs)) :
    Cross (graph fs) (members xs) (groups q (members xs) true ++ groups q (members xs) false) e := by
  obtain ⟨u,v⟩ := e
  obtain ⟨link,mx,my,sep⟩ := crossing_iff.mp m
  exact ⟨mx,my,.inl link,⟨_,covers a (F := members xs) mx,rfl⟩,⟨_,covers a (F := members xs) my,rfl⟩,
    by
      intro C mc cu cv
      obtain ⟨z,_,_,rfl⟩ := in_partition.mp mc
      exact sep (Eq.trans cu (Eq.symm cv))⟩

theorem boundary_actual {r : V} (conn : Connected (graph fs) (members xs) full)
    (kept : r ∈ xs) (avoid : ¬ q.cell x r) (met : hits (members xs) (q.cell x)) :
    Boundary (graph fs) (members xs) (crossing q (surviving fs xs)) (q.cell x) := by
  obtain ⟨z,mz,cz⟩ := met
  obtain ⟨u,v,c,_⟩ := conn (q.cell x) z r mz trivial kept trivial cz avoid
  refine ⟨⟨u,v,c⟩,?_⟩
  rintro i j ⟨iF,jF,ci,cj,e⟩
  have ne : q.rep i ≠ q.rep j := fun eq => cj (eq.symm.trans ci)
  rcases e with ij | ji
  · exact .inl (crossing_iff.mpr ⟨ij,iF,jF,ne⟩)
  exact .inr (crossing_iff.mpr ⟨ji,jF,iF,ne.symm⟩)

/-- The groups here are the current blocks meeting the final tree.
An inactive group cannot be isolated because it excludes the permanent root. -/
theorem History.grouped (h : History I A lam fs s) (fixed : A x = true)
    (conn : Connected (graph fs) full full)
    (trace : Blocks h.hierarchy (graph fs) full (members xs)) (m : f ∈ fs) :
    Grouped h.hierarchy (graph fs) (members xs)
      (groups f.before (members xs) true) (groups f.before (members xs) false)
      (crossing f.before (surviving fs xs)) := by
  have q := h.snapshot m
  have root : x ∈ xs := trace.root (h.safe fixed) trivial
  refine ⟨?_,partition_nodup q.sound,partition_apart _ _,?_,?_,?_,
    fun e me => cross_actual q.sound me,?_⟩
  · have hit := covers q.sound (F := members xs) root
    intro eq
    simp [eq] at hit
  · intro C mem
    obtain ⟨r,_,_,rfl⟩ := in_partition.mp mem
    exact trace.connected (h.subtree (q.member r))
  · intro C mem
    obtain ⟨r,_,_,cold,rfl⟩ := in_groups.mp mem
    exact q.cold r (by simp at cold; exact cold)
  · exact List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist h.norepeat)
  · intro C mem
    obtain ⟨r,_,met,cold,rfl⟩ := in_groups.mp mem
    have rule := q.cold r (by simp at cold; exact cold)
    exact boundary_actual (trace.connected conn) root (h.safe fixed rule) met

noncomputable def ordinaryTime (xs : List V) (es : Pairs V) (f : Frame V) : Period :=
  let active := groups f.before (members xs) true
  ⟨f.move.1,active.length,0,mass (crossing f.before es) active,0,0⟩

theorem History.ordinary_periods (h : History I A lam fs s) (fixed : A x = true)
    (conn : Connected (graph fs) full full)
    (trace : Blocks h.hierarchy (graph fs) full (members xs)) :
    ∀ p ∈ fs.map (ordinaryTime xs (surviving fs xs)),
      OrdinaryPeriod h.hierarchy (graph fs) (members xs) p := by
  intro p m
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨(h.snapshot mem).delay,_,_,_,h.grouped fixed conn trace mem,rfl,Nat.le_refl _⟩

end Orienteering.Growth
