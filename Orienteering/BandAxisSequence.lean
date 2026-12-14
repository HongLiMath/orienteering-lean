import Orienteering.BandAxisChoice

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


/-- Data for one entire comparison window, independently of its neighbors. -/
structure OneWindow (c : Parameters) (I : Instance V) (a : V) (g : Rat)
    (x y : V) (qs es : Pairs V) (h : Carve.Plan V) (M : Nat) : Prop where
  fixed : Stable I g ((c.C:Rat)*g) ((c.K:Rat)*g) c.D c.H (I.vertices.length+1) M x y qs es h
  nonempty : es ≠ []
  count : qs.length ≤ M
  contained : ∀ e ∈ qs, e.1 ∈ chain x es ∧ e.2 ∈ chain x es
  apart : ∃ r, (∀ e ∈ qs, I.d e.1 e.2 ≤ r) ∧
    qs.Pairwise (fun e f => I.d a f.1 + 3*r ≤ I.d a e.1)
  backward : ∀ e ∈ qs, 2*(I.d a e.2 - I.d a e.1) < I.d e.1 e.2

/-- The first list of edges is the comparison walk. The second lists
precisely its edges in windows. Only the latter must stay together. -/
inductive Sequence (c : Parameters) (I : Instance V) (a : V) (g : Rat) :
    V → V → Pairs V → List (Part V) → Pairs V → Nat → Prop where
  | done (x) : Sequence c I a g x x [] [] [] 0
  | gap {x z y fs gs ps ds n} : Trail x z fs → fs ≠ [] →
      Sequence c I a g z y gs ps ds n →
      Sequence c I a g x y (fs++gs) (.gap (x,z)::ps) ds n
  | win {x z y h qs fs gs ps ds M n} : OneWindow c I a g x z qs fs h M →
      (∀ u ∈ chain x fs, ∀ v ∈ centres ps, 8*g < I.d u v) →
      Sequence c I a g z y gs ps ds n →
      Sequence c I a g x y (fs++gs) (.win x h qs::ps) (fs++ds) (M+n)

theorem Sequence.path (s : Sequence c I a g x y es ps ds n) :
    Trail x y es ∧ x = beginAt y ps ∧ ds.Sublist es := by
  induction s with
  | done => exact ⟨.nil _,rfl,.slnil⟩
  | gap tr _ _ ih => exact ⟨tr.append ih.1,rfl,List.sublist_append_of_sublist_right ih.2.2⟩
  | win w _ _ ih => exact ⟨w.fixed.path.append ih.1,rfl,ih.2.2.append_left _⟩

theorem Sequence.ends (s : Sequence c I a g x y es ps ds n) :
    ∀ e ∈ gaps ps, e.1 ∈ chain x es ∧ e.2 ∈ chain x es := by
  induction s with
  | done => simp [gaps]
  | @gap x z y fs gs ps ds n tr _ _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨.head _,(chain_left x fs gs).subset (Carve.Band.last_mem tr)⟩
    exact ⟨(chain_right tr gs).subset (ih _ m).1,(chain_right tr gs).subset (ih _ m).2⟩
  | @win x z y h qs fs gs ps ds M n w _ _ ih =>
    intro e m
    have h := (chain_right w.fixed.path gs).subset
    exact ⟨h (ih e m).1,h (ih e m).2⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
