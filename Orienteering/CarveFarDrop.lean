import Orienteering.CarveDownPieces

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

open Growth.Completion.Restricted.Series.Landmarks
variable {q d : Nat}

theorem distance_bound (nn : 0 ≤ R) (lim : Strip.Limited I a R (route x y xs))
    (stuck : ¬ Separates I a R (route x y xs)) (m : z ∈ route x y xs) :
    I.d x z ≤ 4*R + 6*retreat I a (route x y xs) ∨ I.d x z ≤ R := by
  have fin := descent_bound nn stuck
  have cap : I.d a z ≤ I.d a y + R :=
    Strip.left_bound (xs:=x::xs) nn lim m
  rcases List.mem_cons.mp m with rfl|m
  · right
    rw [I.diag]
    exact nn
  have pair : (x,z) ∈ Grid.pairs (route x y xs) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨z,m,rfl⟩))
  rcases (Grid.projection I (a:=a) (x:=x) (y:=z) nn (lim _ pair)).2 with le | f
  · exact .inr le
  exact .inl (by grind)

theorem Distant.large (h : Distant I a q d R vs) (pos : 0 < R)
    (lim : Strip.Limited I a R vs) :
    ∃ x y xs, List.IsInfix (route x y xs) vs ∧
      ((q:Rat)-3)*R < 6*retreat I a (route x y xs) := by
  obtain ⟨x,y,xs,seg,_,_,stuck,z,m,big⟩ := h
  refine ⟨x,y,xs,seg,?_⟩
  have localLim : Strip.Limited I a R (route x y xs) := by
    obtain ⟨l,r,e⟩ := seg
    rw [← e] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  have w := (settings q d pos).wide
  have step := (distance_bound (Rat.le_of_lt pos) localLim stuck m).resolve_right
    (by grind)
  change ((q+1:Nat):Rat)*R < I.d x z at big
  rw [Rat.natCast_add,Rat.add_mul] at big
  rw [Rat.sub_eq_add_neg,Rat.add_mul]
  grind

end Orienteering.Discount.Carve.Scales
