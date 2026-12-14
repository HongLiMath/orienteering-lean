import Orienteering.BandReturnSegment

namespace Orienteering.Discount.Carve.Band.Returns
open DP
variable {V : Type} {I : Instance V} {x y z a u v w : V}
  {ls rs us ts vs xs ys : List V} {R c : Rat}

theorem route_eq (I : Instance V) (x y : V) (xs : List V) :
    distance I x (xs++[y]) = length I x y xs ∧ last x (xs++[y]) = y := by
  simpa only [distance,last,Rat.add_zero] using join I x y xs []

theorem blocked_bound (blocked : ¬ Scales.CanSeparate I a R (route x y xs))
    (cost : 0 ≤ c) (cover : Strip.Hit I a R (route x y xs) → R ≤ c) :
    4*(I.d a y-I.d a x) ≤ 2*length I x y xs + c := by
  have first : ∀ v ∈ ([]:List V) ++ [x], I.d a v ≤ I.d a x := by simp [Rat.le_refl]
  have ready : Reserved I a R (route x y xs) [x] c := ⟨cost,fun t => .inr (cover t)⟩
  have le := segment (ls:=[]) (rs:=xs++[y]) _ (Nat.le_refl _) blocked first ready
  rw [(route_eq I x y xs).1,(route_eq I x y xs).2] at le
  grind

theorem no_hit (blocked : ¬ Scales.CanSeparate I a R (route x y xs))
    (miss : ¬ Strip.Hit I a R (route x y xs)) :
    2*(I.d a y-I.d a x) ≤ length I x y xs := by
  have h := blocked_bound (c:=0) blocked Rat.le_refl (fun t => (miss t).elim)
  grind

end Orienteering.Discount.Carve.Band.Returns
