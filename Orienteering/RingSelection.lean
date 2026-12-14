import Orienteering.RingSites

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

variable {k δ rad : Rat} {points : List V} {paths : List (Slice V)} {h : Slice V}
  {rings : List (Ring V)} {z : Ring V}


def allSides (rings : List (Ring V)) := rings.flatMap Ring.sides
structure ValidRings (I : Instance V) (A : V → Bool) (lam t g k δ : Rat) (base : V → Bool)
    (rings : List (Ring V)) : Prop where
  valid : ∀ z ∈ rings, ValidRing I A lam t g k δ base z
  apart : (allSides rings).Pairwise SeparateParts

theorem select_rings (fixed : A u = true) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (s : Sites I A base g t k rad points) (ok : ∀ b ∈ pack, Suitable I A lam t g base b)
    (apart : pack.Pairwise Separate)
    (count : points.length * points.length + 2*n ≤ pack.length) :
    ∃ rings ∈ menu I A lam g base n, rings.length = n ∧
      ValidRings I A lam t g k (2*rad) base rings ∧
      ∀ h ∈ allSides rings, h.parent ∈ pack := by
  obtain ⟨xs,eq,listed⟩ := select_segments fixed pos tp gp ok
  have dis : xs.Pairwise SeparateParts := by
    rw [← eq,List.pairwise_map] at apart
    exact apart
  have le : (labels points).length + 2*n ≤ xs.length := by
    rw [← eq,List.length_map] at count
    rw [labels_size]; exact count
  obtain ⟨pairs,tail,len,perm,same⟩ := pair_labels (key I points rad) (labels points)
    (fun x m => (s.key_spec (listed x m)).1) le
  let rs := pairs.map (link I A k)
  have size : rs.length = n := by simp [rs,len]
  have segs : ∀ h ∈ pairs.flatMap ends, Certified I A lam t g base h :=
    fun _ m => listed _ (perm.symm.subset (List.mem_append.mpr (.inl m)))
  have all : ∀ z ∈ rs, ValidRing I A lam t g k (2*rad) base z := by
    intro z m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact s.link_spec (segs _ (List.mem_flatMap.mpr ⟨p,mp,List.mem_cons_self⟩))
      (segs _ (List.mem_flatMap.mpr ⟨p,mp,List.mem_cons_of_mem _ List.mem_cons_self⟩))
      (same p mp)
  refine ⟨rs,system_mem size ?_,size,⟨all,?_⟩,?_⟩
  · intro z m
    obtain ⟨_,l,r,_⟩ := all z m
    exact List.mem_flatMap.mpr ⟨z.root,I.complete _,List.mem_flatMap.mpr
      ⟨z.left,l.2.2,List.mem_map.mpr ⟨z.right,r.2.2,rfl⟩⟩⟩
  · have lifted := perm.pairwise dis (fun {_ _} d => Separate.flip d)
    have subset := (List.pairwise_append.mp lifted).1
    unfold allSides rs
    rw [List.flatMap_map]
    exact subset
  intro h m
  unfold allSides rs at m
  rw [List.flatMap_map] at m
  rw [← eq]
  exact List.mem_map.mpr ⟨h,perm.symm.subset (List.mem_append.mpr (.inl m)),rfl⟩


end Reserve

end Orienteering.Discount
