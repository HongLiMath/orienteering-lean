import Orienteering.BandObstruction

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

/-- Only numerical statements about prices and rewards occur in the
obstruction. No comparison with an unknown candidate walk is needed. -/
def Critical (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (Z : Zone V) (ds : List (V × V)) (u v : V)
    (ys : List V) (gain t : Rat) (h m : Nat) :=
  let f := level J A x Z ds h
  let cost := fun l => 2*expense J Z (Growth.run J A l).periods ds u v ys h + 1010*t
  let H := fun l => arcs (solve J x A l Z ds h)
  (reward I x y xs ≤ f 0 ∧ Costly I a R x y xs J A 0 gain (cost 0) (f 0)) ∨
    ∃ l r, Consecutive (rates J A x m) l r ∧ 0 ≤ l ∧ l ≤ r ∧
      f l < reward I x y xs ∧ reward I x y xs ≤ f r ∧
      Jump I a R x y xs J A l (H l) gain (cost l) ∧
      Costly I a R x y xs J A r gain (cost r) (f r)

theorem Interior.critical (d : Interior I a x y u v R t xs ys) (nn : 0 ≤ t)
    (rp : 0 < R) (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route u v ys) qs) (count : qs.length ≤ k)
    (acc : 0 < h) (m : Nat)
    (bad : Shortfall I a R x y xs (survey I a x y t nn h m k)) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    Critical I a R x y xs J B Z ds u v ys (Transport.span I qs) t h m := by
  intro J ds B Z
  have listed := d.enumerated nn rp nd lim sel count acc m
  have q : value J (route x y xs) = reward I x y xs := (d.contacts.intact nn).2
  have rise := bracket J (mark_start x y u v ds) Z ds h m (route x y xs)
  dsimp only at rise
  rw [q] at rise
  rcases rise with high|⟨l,r,pair,nnl,lr,low,high⟩
  · have mem : (0:Rat) ∈ rates J B x m := .head _
    exact .inl ⟨high,bad.price high (listed _ mem).1⟩
  obtain ⟨left,right⟩ := Param.endpoints pair
  exact .inr ⟨l,r,pair,nnl,lr,low,high,bad.jump low (listed _ left).2,
    bad.price high (listed _ right).1⟩

end Orienteering.Discount.Carve.Band.Boundary
