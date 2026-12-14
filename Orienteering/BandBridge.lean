import Orienteering.BandStrip

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {pre post : List V} {i j : V}

/-- Length accepts a possibly empty list between its endpoints. With
this convention even a gap at the end of a strip needs no special case. -/
theorem via (I : Instance V) (i x y j : V) (pre xs post : List V) :
    length I i j (pre ++ route x y xs ++ post) =
      length I i x pre + length I x y xs + length I y j post := by
  simp only [route,List.append_assoc,List.cons_append,List.nil_append]
  rw [join_length,join_length,Rat.add_assoc]

theorem repeat_ends (I : Instance V) (x y : V) (xs : List V) :
    length I x y (route x y xs) = length I x y xs := by
  have h := via I x x y y [] xs []
  simpa [length,I.diag,Rat.add_zero,Rat.zero_add] using h

theorem bridge (I : Instance V) (a x y : V) (xs : List V) :
    I.d x y + (I.d a y - I.d a x) ≤ 2*length I x y xs := by
  have := direct_le I x y xs
  have := I.triangle a x y
  grind

/-- In an ordered family every earlier subpath is an infix of the prefix
before the last window. Filtering only proves this fact, and is not
used to find that prefix at run time. -/
theorem earlier_infix [DecidableEq V] (nn : 0 ≤ R)
    (nd : (pre++x::post).Nodup) (lim : Strip.Limited I a R (pre++x::post))
    (sub : List.IsInfix xs (pre++x::post)) (low : ∀ z ∈ xs, I.d a z + R < I.d a x) :
    List.IsInfix xs pre := by
  let p := fun z => decide (z ∈ pre)
  have one : xs.filter p = xs := by
    apply List.filter_eq_self.mpr
    intro z m
    have lt := low z m
    apply decide_eq_true
    rcases List.mem_append.mp (sub.sublist.subset m) with m|m
    · exact m
    have := Strip.right_bound nn (Strip.limit_right lim) m
    grind
  have fixed : pre.filter p = pre := List.filter_eq_self.mpr fun _ m => decide_eq_true m
  have off : (x::post).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v m
    have h : v ∉ pre := fun f => (List.nodup_append.mp nd).2.2 v f v m rfl
    simp [p,h]
  have h := sub.filter p
  rw [one,List.filter_append,fixed,off,List.append_nil] at h
  exact h

end Orienteering.Discount.Carve.Band
