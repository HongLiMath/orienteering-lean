import Orienteering.Batch

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Batch
variable {p : Nat} {D : Rat} {jobs : List (Group V)} {j k : Group V}
  {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}

omit [DecidableEq V]


variable {xs : List V}
open Prune

def Hits (bs : List (Block V)) (xs : List V) := ∀ b ∈ bs, ∃ x ∈ xs, b.mask x

theorem minimal (I : Instance V) (has : bs ≠ []) :
    ∃ b ∈ bs, ∀ c ∈ bs, Within c b → Within b c := by
  let size := fun b : Block V => number I.vertices (accepts b.mask)
  have least : ∃ b ∈ bs, ∀ c ∈ bs, size b ≤ size c := by
    induction bs with
    | nil => contradiction
    | cons a bs ih =>
      by_cases nil : bs = []
      · subst bs; exact ⟨a,List.mem_cons_self,by simp⟩
      obtain ⟨b,m,small⟩ := ih nil
      by_cases le : size a ≤ size b
      · refine ⟨a,List.mem_cons_self,?_⟩
        rw [List.forall_mem_cons]
        exact ⟨Nat.le_refl _,fun c k => Nat.le_trans le (small c k)⟩
      refine ⟨b,List.mem_cons_of_mem _ m,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨by omega,small⟩
  obtain ⟨b,m,small⟩ := least
  refine ⟨b,m,?_⟩
  intro c mc inc x mx
  apply Classical.byContradiction
  intro no
  have lt : size c < size b := number_strict I.vertices (A := accepts c.mask)
    (B := accepts b.mask) (fun v h => inc v h) (I.complete x) mx no
  exact Nat.not_lt_of_le (small _ mc) lt

/-- In a laminar family of nonempty sets a minimum hitting set and
a disjoint subfamily of the same size can be chosen together. -/
theorem pack_cover (I : Instance V) (lam : Nested bs) (live : ∀ b ∈ bs, ∃ x, b.mask x) :
    ∃ (xs : List V) (pack : List (Block V)), pack ⊆ bs ∧ pack.Pairwise Separate ∧
      Hits bs xs ∧ xs.length = pack.length := by
  suffices aux : ∀ n (rs : List (Block V)), rs ⊆ bs → rs.length ≤ n →
      ∃ (xs : List V) (pack : List (Block V)), pack ⊆ rs ∧ pack.Pairwise Separate ∧
        Hits rs xs ∧ xs.length = pack.length from aux _ _ (fun _ m => m) (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro rs _ le
    have eq : rs = [] := List.length_eq_zero_iff.mp (by omega)
    subst rs
    exact ⟨[],[],by simp [Hits]⟩
  | succ n ih =>
    intro rs sub len
    by_cases nil : rs = []
    · subst rs; exact ⟨[],[],by simp [Hits]⟩
    obtain ⟨b,m,small⟩ := minimal I nil
    obtain ⟨x,mx⟩ := live b (sub m)
    let rest := rs.filter (fun c => !c.mask x)
    have lt : rest.length < rs.length := List.length_filter_lt_length_iff_exists.mpr
      ⟨b,m,by simp [mx]⟩
    have rem : rest ⊆ rs := fun _ k => (List.mem_filter.mp k).1
    obtain ⟨ys,pack,mem,dis,hits,eq⟩ := ih rest (fun _ k => sub (rem k)) (by omega)
    refine ⟨x::ys,b::pack,?_,?_,?_,by simp [eq]⟩
    · intro c mc
      rcases List.mem_cons.mp mc with rfl | k
      · exact m
      exact rem (mem k)
    · rw [List.pairwise_cons]
      refine ⟨?_,dis⟩
      intro c k
      have mc := rem (mem k)
      have no : ¬c.mask x := by simpa using (List.mem_filter.mp (mem k)).2
      rcases lam b (sub m) c (sub mc) with l | r | d
      · exact False.elim (no (l x mx))
      · exact False.elim (no (small c mc r x mx))
      exact d
    intro c mc
    by_cases yes : c.mask x
    · exact ⟨x,List.mem_cons_self,yes⟩
    obtain ⟨v,k,mv⟩ := hits c (List.mem_filter.mpr ⟨mc,by simp [yes]⟩)
    exact ⟨v,List.mem_cons_of_mem _ k,mv⟩


end Batch

end Orienteering.Discount
