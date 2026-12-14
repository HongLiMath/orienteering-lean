import Orienteering.ZoneMargin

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


variable {Z : List V} {ρ t : Rat}

def Many (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (walks : Group V → List (V × V)) (Z : List V) (ρ : Rat) (K : Nat) :=
  ∃ pack : List (Block V), K < pack.length ∧ pack.Pairwise Separate ∧
    ∀ b ∈ pack, Large I fs jobs walks Z ρ b

theorem price_or_pack (pos : 0 ≤ lam) (tp : 0 ≤ t)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (h : Margin I jobs walks Z ρ) (K : Nat) :
    missed I (run I A lam).periods jobs walks ≤ 2*(((Z.length + K : Nat) : Rat)*t) ∨
      Many I (run I A lam).periods jobs walks Z ρ K := by
  let fs := (run I A lam).periods
  let exc := exceptions I fs jobs walks Z
  have inc : exc ⊆ increments fs := fun _ m => (List.mem_filter.mp m).1
  have nesting : Nested exc := fun _ a _ b => laminar (record I A pos).1 _ (inc a) _ (inc b)
  obtain ⟨vs,pack,sub,apart,hit,len⟩ := pack_cover I nesting (fun _ k => inhabited (inc k))
  by_cases count : K < pack.length
  · exact Or.inr ⟨pack,count,apart,fun _ m => h.wide (sub m)⟩
  have coverage : ∀ b ∈ increments fs, excludedAt I jobs walks b →
      0 < b.weight → ∃ v ∈ Z ++ vs, b.mask v := by
    intro b m bad p
    by_cases touch : pin Z b
    · obtain ⟨x,k,mx⟩ := List.any_eq_true.mp touch
      exact ⟨x,List.mem_append.mpr (.inl k),mx⟩
    have yes : b ∈ exc := List.mem_filter.mpr ⟨m,
      (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨bad,by simp [touch]⟩,decide_eq_true p⟩⟩
    obtain ⟨v,k,mv⟩ := hit b yes
    exact ⟨v,List.mem_append.mpr (.inr k),mv⟩
  have le : (Z ++ vs).length ≤ Z.length + K := by rw [List.length_append]; omega
  exact Or.inl (Rat.le_trans (covered pos tp (fun _ _ e => early_merged merged e) coverage)
    (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) tp) (by decide)))


end Batch

end Orienteering.Discount
