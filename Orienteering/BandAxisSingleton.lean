import Orienteering.BandAxisInherit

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


omit [DecidableEq V] in
theorem word_of_path (h : Trail x y es) (ne : es ≠ []) :
    ∃ zs, es = Prune.Path.steps x y zs := by
  induction h with
  | nil => contradiction
  | @cons z x y es tr ih =>
    by_cases empty : es = []
    · subst es
      cases tr
      exact ⟨[],rfl⟩
    obtain ⟨ls,eq⟩ := ih empty
    exact ⟨z::ls,by rw [eq]; rfl⟩

theorem Sequence.word (s : Sequence c I a g x y es ps ds n) :
    (x = y ∧ es = [] ∧ ps = []) ∨ ∃ zs, es = Prune.Path.steps x y zs := by
  by_cases ne : es ≠ []
  · exact .inr (word_of_path s.path.1 ne)
  cases s with
  | done => exact .inl ⟨rfl,rfl,rfl⟩
  | gap _ neq _ => exact False.elim (ne (by simp [neq]))
  | win w => exact False.elim (ne (by simp [w.nonempty]))

theorem single_column (c : Parameters) (I : Instance V) (a b x : V)
    (g ρ δ : Rat) (nn : 0 ≤ β) (ap : 0 ≤ α) :
    let book := build c I a b g β ρ nn
    Assigned I a b book i j x [x] →
    Orienteering.Grid.fee I a R x (book.node I a b j) = 0 →
    Portion I a b book R δ i j [x] (guaranteed I x x β α [] 1) 1 := by
  intro book ad free
  have m : (⟨i,j,.walk x []⟩ : Proposal V) ∈ book.fixed := by
    have k := included_single I a b book.ports ad.left ad.right
    change (⟨i,j,.walk (book.node I a b i) []⟩ : Proposal V) ∈ _ at k
    rw [ad.start] at k
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr k)))
  have h := single_portion x δ ad.start m ad.right ad.nested (ad.region _ (.head _)) free
  exact ⟨h.1,h.2.weaken (single_payment ap I x β) (Nat.le_refl _)⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
