import Orienteering.BandAxisGapOrder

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

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


def InSequence (I : Instance V) (a : V) (D vs : List V) :=
  ∀ u ∈ D, ∀ v ∈ D, Precedes vs u v → I.d a u ≤ I.d a v

omit [DecidableEq V] in
theorem InSequence.restrict (h : InSequence I a D' vs)
    (small : us ⊆ D') (sub : List.IsInfix zs vs) : InSequence I a us zs :=
  fun u m v p b => h u (small m) v (small p) (b.lift sub)

omit [DecidableEq V] in
theorem restrict_contacts (hit : Contacts I a R β D' vs) (sub : List.IsInfix zs vs)
    (small : us ⊆ D') (inside : us ⊆ zs) : Contacts I a R β us zs := by
  intro z m
  obtain ⟨⟨r,h⟩,cap⟩ := hit z (small m)
  exact ⟨⟨r,h.pos,h.nn,h.small,h.near,inside m,h.clean.sub sub,limited_infix h.cap sub⟩,
    fun w k => cap w (sub.subset k)⟩

theorem Sequence.inside (s : Sequence c I a g x y es ps ds n) :
    markers x y ps ⊆ chain x es := by
  intro z m
  obtain ⟨e,k,p⟩ := List.mem_flatMap.mp m
  obtain ⟨l,r⟩ := s.ends _ k
  unfold Search.ends at p
  split at p <;> split at p <;> simp at p <;> grind

theorem Sequence.ordered (s : Sequence c I a g x y es ps ds n)
    (nd : (chain x es).Nodup)
    (hit : Contacts I a R β (markers x y ps) (chain x es))
    (order : InSequence I a (markers x y ps) (chain x es)) :
    Ordered (I.d a) x y (markers x y ps) (gaps ps) β := by
  have l (e) (m : e ∈ gaps ps) (ne : e.1 ≠ x) : e.1 ∈ markers x y ps :=
    List.mem_flatMap.mpr ⟨_,m,by simp [Search.ends,ne]⟩
  have r (e) (m : e ∈ gaps ps) (ne : e.2 ≠ y) : e.2 ∈ markers x y ps :=
    List.mem_flatMap.mpr ⟨_,m,by simp [Search.ends,ne]⟩
  refine ⟨l,r,?_,?_⟩
  · intro e m
    have p := s.steps_before e m
    by_cases ex : e.1 = x
    · by_cases ey : e.2 = y
      · exact .inr (.inr ⟨ex,ey⟩)
      obtain ⟨_,h⟩ := (hit _ (r e m ey)).1
      exact .inr (.inl ⟨.inl ex,(close_order h).1 p⟩)
    by_cases ey : e.2 = y
    · obtain ⟨_,h⟩ := (hit _ (l e m ex)).1
      exact .inr (.inl ⟨.inr ey,(close_order h).2 (p.imp_left Eq.symm)⟩)
    exact .inl (order _ (l _ m ex) _ (r _ m ey) p)
  apply (s.gap_pairs nd).imp_of_mem
  rintro e f m p ⟨ey,fx,early⟩
  exact ⟨ey,fx,r e m ey,l f p fx,order _ (r _ m ey) _ (l _ p fx) early⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
