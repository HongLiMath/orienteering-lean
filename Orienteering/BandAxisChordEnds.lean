import Orienteering.BandAxisBackward

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}


/-- Either endpoint of the original edge is close to the interpolated vertex. -/
def Supported (I : Instance V) (p : Node V m) (vs : List V) (t : Rat) :=
  ∃ x ∈ vs, ∃ y ∈ vs, ∃ l r, Chord I p x y l r ∧
    (subdivide I m).d p (.inl x) ≤ t ∧ (subdivide I m).d p (.inl y) ≤ t

omit [DecidableEq V] in
theorem support_self (pos : 0 ≤ t) (mem : x ∈ vs) (m : Nat) :
    Supported I (m := m) (.inl x) vs t :=
  ⟨_,mem,_,mem,_,_,endpoint I x m,by rw [(subdivide I m).diag]; exact pos,
    by rw [(subdivide I m).diag]; exact pos⟩

omit [DecidableEq V] in
theorem support_edge (le : I.d x y ≤ t) (mem : p ∈ trail x y m m)
    (mx : x ∈ vs) (my : y ∈ vs) : Supported I p vs t := by
  obtain ⟨l,r,c⟩ := on_edge I mem
  have h := near_edge (I := I) (W := 0) (z := p) mem le
    (by rw [(subdivide I m).diag]; exact Rat.le_refl)
  rw [Rat.zero_add] at h
  exact ⟨_,mx,_,my,_,_,c,h⟩

omit [DecidableEq V] in
theorem support (pos : 0 ≤ t) (fine : steps_le I t vs) (mem : p ∈ refined m vs) :
    Supported I p vs t := by
  induction vs with
  | nil => exact (List.not_mem_nil mem).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      obtain rfl := List.mem_singleton.mp mem
      exact support_self pos (.head _) _
    | cons y ys =>
      rw [refined_pair,List.mem_cons,List.mem_append] at mem
      rcases mem with rfl|hit|tail
      · exact support_self pos (.head _) _
      · exact support_edge fine.1 hit (.head _) (.tail _ (.head _))
      obtain ⟨u,mu,v,mv,h⟩ := ih fine.2 tail
      exact ⟨_,.tail _ mu,_,.tail _ mv,h⟩

omit [DecidableEq V] in
theorem pull_back (hp : Supported I p vs t) (hq : Supported I q us t)
    (rev : backward (subdivide I m) (.inl a) p q) :
    ∃ x ∈ vs, ∃ y ∈ us, backward I a x y ∧ (subdivide I m).d p q ≤ I.d x y + 2*t := by
  let J := subdivide I m
  obtain ⟨x,mx,y,my,l,r,c,dx,dy⟩ := hp
  obtain ⟨u,mu,v,mv,s,w,b,du,dv⟩ := hq
  have left : ∃ z ∈ vs, J.d p (.inl z) ≤ t ∧ backward J (.inl a) (.inl z) q := by
    rcases c.at_left rev with h|h
    · exact ⟨_,mx,dx,h⟩
    exact ⟨_,my,dy,h⟩
  obtain ⟨z,mz,dz,k⟩ := left
  have right : ∃ f ∈ us, J.d q (.inl f) ≤ t ∧ backward J (.inl a) (.inl z) (.inl f) := by
    rcases b.at_right k with h|h
    · exact ⟨_,mu,du,h⟩
    exact ⟨_,mv,dv,h⟩
  obtain ⟨f,mf,df,g⟩ := right
  have d₁ := J.triangle p (.inl z) q
  have d₂ := J.triangle (.inl z) (.inl f) q
  rw [J.symm (.inl f) q,Refine.original] at d₂
  simp only [backward,J,Refine.original] at g
  exact ⟨_,mz,_,mf,g,by grind⟩

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
