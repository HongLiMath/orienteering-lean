import Orienteering.VirtualQuota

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


theorem covers (I : Instance V) (m : (x,y) ∈ H) :
    (seed I H).name x = (seed I H).name y :=
  Wood.scan_covers I (Wood.empty V) m

theorem splice (I : Instance V) (A : V → Bool) (es ds : Pairs V) (x y z : V) :
    Insert I A (es ++ (x,z)::ds) (es ++ (x,y)::(y,z)::ds) x y := by
  let old := es ++ (x,z)::ds
  let fresh := es ++ (x,y)::(y,z)::ds
  let more := old ++ [(x,y)]
  have m : (x,z) ∈ old := List.mem_append.mpr (.inr (.head _))
  have l : (x,y) ∈ fresh := List.mem_append.mpr (.inr (.head _))
  have r : (y,z) ∈ fresh := List.mem_append.mpr (.inr (.tail _ (.head _)))
  have extra : (x,y) ∈ more := List.mem_append.mpr (.inr (.head _))
  refine ⟨.inr ⟨_,m,.inl rfl⟩,?_,?_⟩
  · rw [← seed_append]
    apply same_of_cover
    · intro e me
      rcases List.mem_append.mp me with a | a
      · exact covers I (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl a))))
      rcases List.mem_cons.mp a with rfl | a
      · exact covers I extra
      rcases List.mem_cons.mp a with rfl | a
      · exact (covers I extra).symm.trans (covers I (List.mem_append.mpr (.inl m)))
      exact covers I (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (.tail _ a)))))
    intro e me
    rcases List.mem_append.mp me with a | a
    · rcases List.mem_append.mp a with a | a
      · exact covers I (List.mem_append.mpr (.inl a))
      rcases List.mem_cons.mp a with rfl | a
      · exact (covers I l).trans (covers I r)
      exact covers I (List.mem_append.mpr (.inr (.tail _ (.tail _ a))))
    have eq := List.eq_of_mem_singleton a
    exact eq.symm ▸ covers I l
  intro w
  have path (H : Pairs V) (e : V × V) :
      onPath (es ++ e::H) w ↔ onPath es w ∨ (w = e.1 ∨ w = e.2) ∨ onPath H w := by
    simp [onPath,or_and_right,exists_or]
  rw [path,path]
  have tail : onPath ((y,z)::ds) w ↔ (w = y ∨ w = z) ∨ onPath ds w := by
    simp [onPath,or_and_right,exists_or]
  rw [tail]
  grind

omit [DecidableEq V] in
theorem splice_length (I : Instance V) (es ds : Pairs V) (x y z : V) :
    total (Discount.metric I) (es ++ (x,y)::(y,z)::ds) ≤
      total (Discount.metric I) (es ++ (x,z)::ds) + 2*I.d x y := by
  rw [total_append,total_append,total,total,total]
  simp only [Discount.metric]
  have h := I.triangle y x z
  rw [I.symm y x] at h
  grind

theorem splice_anchored (a : Anchored I A (es ++ (x,z)::ds) xs) (y : V) :
    Anchored I A (es ++ (x,y)::(y,z)::ds) xs := by
  let p := splice I A es ds x y z
  have old (v) (m : onPath (es ++ (x,z)::ds) v) :
      ∃ r ∈ xs, A r = true ∧ (seed I (es ++ (x,y)::(y,z)::ds)).name v =
        (seed I (es ++ (x,y)::(y,z)::ds)).name r := by
    obtain ⟨r,mr,b,e⟩ := a v m
    exact ⟨_,mr,b,p.eq.2 (old_skip I _ x y e)⟩
  have mx : (x,z) ∈ es ++ (x,z)::ds := List.mem_append.mpr (.inr (.head _))
  have xy : (x,y) ∈ es ++ (x,y)::(y,z)::ds := List.mem_append.mpr (.inr (.head _))
  have subset (v) (m : onPath (es ++ (x,y)::(y,z)::ds) v) :
      onPath (es ++ (x,z)::ds) v ∨ v = y := by
    have h := (splice I (fun _ => false) es ds x y z).pins v
    simpa only [Bool.false_eq_true,false_or] using h.mp (.inr m)
  intro v m
  rcases subset v m with was | rfl
  · exact old v was
  obtain ⟨r,mr,b,e⟩ := old x ⟨_,mx,.inl rfl⟩
  exact ⟨_,mr,b,(covers I xy).symm.trans e⟩


end Virtual

end Orienteering.Growth.Completion
