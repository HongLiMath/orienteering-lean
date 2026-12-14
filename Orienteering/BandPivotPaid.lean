import Orienteering.BandPivotDistance

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

/-- A check on distances and rewards of the two computed rows. It
allows the choice of the terminal to depend on the actual deletion.
No estimate on the total growth time is required. -/
def LocalChange (I J : Instance V) (x y : V) (B M : V → Bool)
    (qs ds : Pairs V) (m : Nat) (l r : Rat) :=
  let H := rowArcs J x B M ds m l
  let G := rowArcs J x B M ds m r
  ∃ u, B u ∧ ∃ vs c, Covers J B H vs ∧ TreeCost J B vs c ∧
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
      lower J d < value J d.1 →
      ∃ z, B z ∧ 2*c + prior J u (order J x y B H G r) + 2*J.d z d.2 ≤ reserve I J x y qs H

theorem adjust_paid (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    f l < reward I x y xs → reward I x y xs ≤ f r →
    LocalChange I J x y B M qs ds m l r →
    Success sc I a R x y xs := by
  intro M J ds B m f l r pair low high paid
  obtain ⟨u,pin,vs,c,rep,tree,price⟩ := paid
  obtain ⟨p,mp,d,md,lo,hi,w,mw,re,bill⟩ :=
    geometry sc rp nd sm lim sel count l r pair low high u pin vs c rep tree
  obtain ⟨z,fixed,cost⟩ := price p mp d md (by grind)
  specialize bill z fixed
  have lp := nonneg_rates J B x (ends pair).1
  have cap := (room rp nd sm lim sel small big l lp).2
  have le := Rat.mul_le_mul_of_nonneg_left
    (show lower J d - reward I x y xs ≤ 0 by grind)
    (Rat.mul_nonneg (by decide : (0:Rat) ≤ 4) lp)
  have pos := (beta_small rp).1
  have eq := Rat.div_mul_cancel (a:=beta R) (b:=8) (by decide)
  rw [Rat.mul_zero] at le
  refine ⟨_,mw,afford rp ?_,Rat.le_trans hi re⟩
  unfold reserve at cost
  dsimp only [M,J,ds,B,m] at cost le
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
