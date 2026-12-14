import Orienteering.BandTrim

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {B W U : Rat}

theorem narrow (nn : 0 ≤ R) (lim : Strip.Limited I a R (route x y xs))
    (left : B ≤ I.d a x) (right : I.d a y ≤ B + W) (size : 2*(W+R) ≤ U)
    (room : R ≤ U) : ∀ z ∈ route x y xs, I.d x z ≤ U := by
  intro z m
  have hi := Strip.left_bound (xs:=x::xs) (x:=y) nn lim m
  rcases List.mem_cons.mp m with rfl|m
  · rw [I.diag]; grind
  have p : (x,z) ∈ Grid.pairs (route x y xs) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))
  have := (Grid.projection I (a:=a) (x:=x) (y:=z) nn (lim _ p)).2
  grind

theorem sub_limit (lim : Strip.Limited I a R vs) (sub : List.IsInfix xs vs) :
    Strip.Limited I a R xs := by
  obtain ⟨l,r,rfl⟩ := sub
  exact Strip.limit_right (Strip.limit_left lim)

/-- A bound on the spread of the starting projections suffices. The
subpath itself is allowed to turn back inside the interval. -/
theorem crop (nn : 0 ≤ R) (lim : Strip.Limited I a R vs)
    (sel : Selection I a R vs qs) (ne : 0 < qs.length)
    (range : ∀ e ∈ qs, B ≤ I.d a e.1 ∧ I.d a e.1 ≤ B+W)
    (size : 2*(W+3*R) ≤ U) (room : R ≤ U) :
    ∃ x y xs, List.IsInfix (route x y xs) vs ∧ Selection I a R (route x y xs) qs ∧
      ∀ z ∈ route x y xs, I.d x z ≤ U := by
  let P := fun z => B-R ≤ I.d a z ∧ I.d a z ≤ B+W+R
  have close : ∀ e ∈ qs, P e.1 ∧ P e.2 := by
    intro e m
    obtain ⟨l,r⟩ := range e m
    have cap := lim e (sel.mem e m) (sel.bad e m)
    have upper := I.triangle a e.1 e.2
    have lower := I.triangle a e.2 e.1
    rw [I.symm e.2 e.1] at lower
    unfold P
    grind
  obtain ⟨x,y,xs,sub,first,last,inside⟩ := trim_pairs P sel.mem close ne
  refine ⟨x,y,xs,sub,⟨inside,sel.bad,sel.spaced⟩,?_⟩
  unfold P at first last
  exact narrow (W:=W+2*R) nn (sub_limit lim sub) first.1 (by grind) (by grind) room

end Orienteering.Discount.Carve.Band
