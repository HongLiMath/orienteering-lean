import Orienteering.BandReturnDirect

namespace Orienteering.Discount.Carve.Band.Returns
open DP
variable {V : Type} {I : Instance V} {x y z a u v w : V}
  {ls rs us ts vs xs ys : List V} {R c : Rat}

theorem far_projection (pos : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    2*R ≤ I.d a y-I.d a x ∧ I.d x y ≤ 2*(I.d a y-I.d a x) := by
  obtain ⟨z,m,d⟩ := far
  have m' : z ∈ xs++[y] := by
    rcases List.mem_cons.mp m with rfl|h
    · rw [I.diag] at d
      grind
    exact h
  have f : ¬ Grid.bad I a (x,z) := by
    intro t
    have k := lim (x,z) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨z,m',rfl⟩))) t
    change I.d x z ≤ R at k
    grind
  have b := Strip.left_bound (Rat.le_of_lt pos) (Strip.limit_right
    (xs:=[x]) (ys:=xs++[y]) lim) m'
  change ¬ 2*(I.d a z - I.d a x) < I.d x z at f
  have p : 2*R ≤ I.d a y-I.d a x := by grind
  refine ⟨p,?_⟩
  by_cases yes : Grid.bad I a (x,y)
  · have k := lim (x,y) (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨y,List.mem_append.mpr (.inr (.head _)),rfl⟩))) yes
    change I.d x y ≤ R at k
    grind
  exact Rat.not_lt.mp yes

end Orienteering.Discount.Carve.Band.Returns
