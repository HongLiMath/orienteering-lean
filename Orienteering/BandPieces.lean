import Orienteering.BandSpan
import Orienteering.CarvePair

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

theorem Selection.pieces (pos : 0 < R) (lim : Strip.Limited I a R (chain x es))
    (tr : Trail x y es) (sel : Selection I a R (chain x es) qs) :
    Pieces x y qs es := by
  induction qs generalizing es y with
  | nil => exact .base tr
  | cons e qs ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨pre,mid,post,l,m,r,rfl⟩ := trail_pair tr (sel.mem _ (.head _))
    have eq : chain x (pre++mid++post) = chain x pre ++ (mid++post).map Prod.snd := by
      simp [chain]
    rw [eq] at lim sel
    have first := sel.earlier pos lim (last_mem l)
    exact .step (ih (Strip.limit_left lim) l first) m r

theorem Selection.simultaneous (pos : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) :
    Pieces x y qs (steps x y xs) := by
  rw [← chain_steps] at lim sel
  exact sel.pieces pos lim (trail_steps x y xs)

end Orienteering.Discount.Carve.Band
