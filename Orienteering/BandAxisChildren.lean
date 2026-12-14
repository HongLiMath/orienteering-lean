import Orienteering.BandAxisClear

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

omit [DecidableEq V] in
theorem Adjusted.shrink (h : Adjusted I a x β ρ D' l r) (sub : us ⊆ D') :
    Adjusted I a x β ρ us l r := by
  intro z diff
  obtain ⟨d,k⟩ := h z diff
  exact ⟨d,legal_iff.mpr (fun _ m => legal_iff.mp k _ (sub m))⟩

omit [DecidableEq V] in
theorem along_cut (u v : V) (l r : List V) :
    let vs := (l++[u])++v::r
    (u,v) ∈ Orienteering.Grid.pairs vs ∧
    (∀ z ∈ l++[u], z = u ∨ (z,u) ∈ Orienteering.Grid.pairs vs) ∧
    (∀ z ∈ v::r, v = z ∨ (v,z) ∈ Orienteering.Grid.pairs vs) := by
  intro vs
  refine ⟨(Strip.pairs_join ..).mpr (.inr (.inr ⟨List.mem_append.mpr (.inr (.head _)),.head _⟩)),?_,?_⟩
  · intro z m
    rcases List.mem_append.mp m with m|m
    · exact .inr ((Strip.pairs_join ..).mpr
        (.inl ((Strip.pairs_join ..).mpr (.inr (.inr ⟨m,.head _⟩)))))
    exact .inl (List.mem_singleton.mp m)
  intro z m
  rcases List.mem_cons.mp m with eq|m
  · exact .inl eq.symm
  exact .inr ((Strip.pairs_join ..).mpr
    (.inr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))))))

omit [DecidableEq V] in
theorem divided (ad : Assigned I a b book i j x (lefts++rights))
    (valid : n ≤ book.ports.length+1) (loc : book.node I a b n = v)
    (front : (book.states I a b).past n = us)
    (old : (book.states I a b).past i ⊆ us) (new : us ⊆ (book.states I a b).past j)
    (l : ∀ z ∈ lefts, z ∈ us) (r : ∀ z ∈ rights, z ∉ us) :
    Assigned I a b book i n x lefts ∧ Assigned I a b book n j v rights := by
  refine ⟨⟨ad.start,ad.left,valid,by rw [front]; exact old,?_⟩,
    ⟨loc,valid,ad.right,by rw [front]; exact new,?_⟩⟩
  · intro z m
    exact ⟨(ad.region _ (List.mem_append.mpr (.inl m))).1,by rw [front]; exact l _ m⟩
  intro z m
  exact ⟨by rw [front]; exact r _ m,(ad.region _ (List.mem_append.mpr (.inr m))).2⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
