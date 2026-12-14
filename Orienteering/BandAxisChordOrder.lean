import Orienteering.BandAxisChordEnds

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}


omit [DecidableEq V] in
theorem first_edge (pos : 0 ≤ R) (le : I.d x y ≤ 12*R)
    (mem : p ∈ (.inl x :: trail x y m m)) :
    Supported I p [x,y] (12*R) ∧ (subdivide I m).d p (.inl x) ≤ 12*R := by
  rcases List.mem_cons.mp mem with rfl|h
  · exact ⟨support_self (by grind) (.head _) _,by rw [(subdivide I m).diag]; grind⟩
  have d := near_edge (I := I) (W := 0) (z := p) h le
    (by rw [(subdivide I m).diag]; exact Rat.le_refl)
  exact ⟨support_edge le h (.head _) (.tail _ (.head _)),by rw [Rat.zero_add] at d; exact d.1⟩

omit [DecidableEq V] in
theorem original_order (pos : 0 ≤ R) (lim : Strip.Limited I a R (x::y::ys))
    (left : u ∈ [x,y]) (right : v ∈ y::ys) (rev : backward I a u v) : I.d u v ≤ R := by
  rcases List.mem_cons.mp left with rfl|l
  · exact lim (u,v) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,right,rfl⟩))) rev
  obtain rfl := List.mem_singleton.mp l
  rcases List.mem_cons.mp right with rfl|t
  · rw [I.diag]; exact pos
  exact lim (u,v) (List.mem_append.mpr (.inr (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨v,t,rfl⟩))))) rev

omit [DecidableEq V] in
theorem limited (pos : 0 ≤ R) (fine : steps_le I (12*R) vs)
    (lim : Strip.Limited I a R vs) (m : Nat) :
    Strip.Limited (subdivide I m) (.inl a) (25*R) (refined m vs) := by
  induction vs with
  | nil => simp [Strip.Limited,refined,Grid.pairs]
  | cons x xs ih =>
    cases xs with
    | nil => simp [Strip.Limited,refined,Refine.expand,Grid.pairs]
    | cons y ys =>
      let J := subdivide I m
      have tail := Strip.limit_right (xs := [x]) lim
      have eq : refined m (x::y::ys) = (.inl x :: trail x y m m) ++ refined m (y::ys) := rfl
      rintro ⟨p,q⟩ mem rev
      rw [eq,Strip.pairs_join] at mem
      rcases mem with h|h|⟨hp,hq⟩
      · obtain ⟨hp,hq⟩ := Carve.Band.ends_mem h
        have l := (first_edge pos fine.1 (p := p) hp).2
        have r := (first_edge pos fine.1 (p := q) hq).2
        have d := J.triangle p (.inl x) q
        rw [J.symm (.inl x) q] at d
        change J.d p q ≤ 25*R
        grind
      · exact ih fine.2 tail (p,q) h rev
      obtain ⟨u,mu,v,mv,b,d⟩ := pull_back (first_edge pos fine.1 (p := p) hp).1
        (support (vs := y::ys) (by grind : 0 ≤ 12*R) fine.2 (p := q) hq) (a := a) rev
      have h := original_order pos lim mu mv b
      change J.d p q ≤ 25*R
      grind

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
