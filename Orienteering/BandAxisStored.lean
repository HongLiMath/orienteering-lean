import Orienteering.BandAxisSliceDistance

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Carve.Band Carve.Band.Boundary
variable {l r b σ γ δ : Rat} {u w : V} {e : V × V} {fs gs hs ds ts : Pairs V}

variable {S : Slice I a R l r x u v w y fs hs ts gs}
  {mid : List (Part V)} {ps : List (Part V)}


/-- A large deviation needs both of its endpoints in the interior
of protected windows. An edge incident to either endpoint can then
never separate two recursive subproblems. -/
def Stored (I : Instance V) (a : V) (γ : Rat) (x : V) (es ds qs : Pairs V) :=
  ∀ e ∈ significant I a γ (chain x es),
    I.d e.1 e.2 ≤ Transport.span I qs ∧
    ∀ f ∈ es, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → f ∈ ds

omit [DecidableEq V] in
theorem pair_order (pos : 0 ≤ γ)
    (edge : ∀ e ∈ significant I a γ vs, e.1 ≠ x ∧ e.2 ≠ x) :
    AtBoundary I a γ vs x := by
  constructor
  · intro z ord
    rcases ord with rfl|m
    · simp only [InOrderAt,I.diag]; grind
    apply Grid.projection I pos
    intro bad
    exact Rat.not_lt.mp fun lt => (edge (z,x) (significant_iff.mpr ⟨m,bad,lt⟩)).2 rfl
  intro z ord
  rcases ord with rfl|m
  · simp only [InOrderAt,I.diag]; grind
  apply Grid.projection I pos
  intro bad
  exact Rat.not_lt.mp fun lt => (edge (x,z) (significant_iff.mpr ⟨m,bad,lt⟩)).1 rfl

omit [DecidableEq V] in
theorem adjacent (tr : Trail x y es) (m : List.IsInfix [u,v] (chain x es)) :
    (u,v) ∈ es := by
  obtain ⟨l,r,eq⟩ := m
  obtain ⟨fs,gs,rfl,_,_⟩ := connector (u := u) (v := v) (l := l) (r := r)
    tr (by simpa using eq.symm)
  exact List.mem_append.mpr (.inr (.head _))

omit [DecidableEq V] in
theorem Stored.exterior (s : Stored I a γ x es ds qs) (pos : 0 ≤ γ) (tr : Trail x y es) :
    Exterior I a γ (chain x es) ds := by
  intro u v m free
  have h (e) (p : e ∈ significant I a γ (chain x es)) :=
    mt ((s e p).2 _ (adjacent tr m)) free
  exact ⟨pair_order pos (fun e p => by have := h e p; simp only at this; grind),
    pair_order pos (fun e p => by have := h e p; simp only at this; grind)⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
