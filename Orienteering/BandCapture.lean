import Orienteering.BandMask

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {l r : Rat} {pre post : List V}

theorem keep_pair (h : Border I a t l r x y xs pre post)
    (mem : f ∈ Grid.pairs (pre ++ route x y xs ++ post))
    (ll : l ≤ I.d a f.1) (rr' : I.d a f.2 ≤ r) : f ∈ Grid.pairs (route x y xs) := by
  have not_pre : f.1 ∉ pre := fun m => Rat.not_lt.mpr ll (h.before _ m)
  have not_post : f.2 ∉ post := fun m => Rat.not_lt.mpr rr' (h.after _ m)
  rcases (Strip.pairs_join ..).mp mem with w|w|w
  · rcases (Strip.pairs_join ..).mp w with m|m|m
    · exact False.elim (not_pre (ends_mem m).1)
    · exact m
    exact False.elim (not_pre m.1)
  · exact False.elim (not_post (ends_mem w).2)
  exact False.elim (not_post w.2)

/-- Every significant pair assigned to the same centre has both ends
in the window. Its first vertex avoids both quiet boundary regions. -/
theorem capture (enough : 6*R < H) (pos : 0 < R)
    (lim : Strip.Limited I a R vs) (eq : vs = pre ++ route x y xs ++ post)
    (h : Border I a t l r x y xs pre post) (cl : Quiet I a t H l vs)
    (cr : Quiet I a t H r vs) (sel : Selection I a R (route x y xs) qs)
    (me : e ∈ qs) (near : Near I a R f e) (sig : f ∈ significant I a t vs) :
    f ∈ Grid.pairs (route x y xs) := by
  subst vs
  have bound := sub_limit lim (show List.IsInfix (route x y xs)
    (pre ++ route x y xs ++ post) from ⟨pre,post,rfl⟩)
  have mem := (ends_mem (sel.mem e me)).1
  have left := Strip.right_bound (Rat.le_of_lt pos) bound mem
  have right := Strip.left_bound (xs:=x::xs) (x:=y) (Rat.le_of_lt pos) bound mem
  have start := h.start
  have fin := h.finish
  have lc := cl f sig
  have rc := cr f sig
  unfold Near at near
  obtain ⟨m,bad,_⟩ := significant_iff.mp sig
  have dist := lim f m bad
  have upper := I.triangle a f.1 f.2
  have lower := I.triangle a f.2 f.1
  rw [I.symm f.2 f.1] at lower
  exact keep_pair h m (by grind) (by grind)

end Orienteering.Discount.Carve.Band
