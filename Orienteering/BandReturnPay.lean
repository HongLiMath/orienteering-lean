import Orienteering.BandReturnStart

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
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
def ReturnsPay (I J : Instance V) (a x y : V) (B M : V → Bool)
    (ds : Pairs V) (m : Nat) (R saving l r : Rat) :=
  let f := level J B x (zoneOf M B) ds (m+1)
  let H := rowArcs J x B M ds m l
  let G := rowArcs J x B M ds m r
  ∃ u, B u ∧ ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    let lo := max (f l) (lower J d)
    let hi := min (f r) (value J d.1)
    lo < hi → Early I a x y R hi ∨
    ∃ vs φ c, Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    ∃ ys ψ C, Covers J B G ys ∧ Pivot.Links J B G ys ψ C ∧
    ∃ z, B z ∧ ∃ b, (Floor I J x y B M ds m R lo b ∨
      2*b ≤ 4*(I.d a y-I.d a x)-R) ∧
      min (rightBound I J x y B M ds m r ys C)
          (leftBound I J x y B M ds m l vs c z p.1 d) +
        (I.d a y - I.d a x) + saving ≤ 2*b

theorem returns_pay (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R)
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z)
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    f l < reward I x y xs → reward I x y xs ≤ f r →
    ReturnsPay I J a x y B M ds m R (targetSaving I a R x y xs) l r →
    Success sc I a R x y xs := by
  intro M J ds B m f l r pair low high patches
  obtain ⟨u,pin,patch⟩ := patches
  have lp := nonneg_rates J B x (ends pair).1
  have legal : (zoneOf M B).Legal (steps x y xs) :=
    channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have paired := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal (mark_start x y x y ds) lp (cap_bound J x) (Nat.succ_pos m)).1
  obtain ⟨p,mp,d,md,lo,hi,_⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high u pin _ (cover_roots J paired)
  obtain ⟨left,right,strict⟩ := overlap low high lo hi
  rcases patch p mp d md strict with easy|⟨vs,φ,c,rep,tree,ys,ψ,C,coverY,next,z,fixed,b,pay,ok⟩
  · exact early_success sc rp nd sm lim geom far easy right
  obtain ⟨w,mw,gain,cost⟩ := both_bounds sc rp nd sm lim sel count l r pair ys coverY next u pin
    vs rep tree p mp d md z fixed
  have le : b ≤ length I x y xs := by
    rcases pay with orig|len
    · exact floor_sound rp nd sm lim sel _ (Rat.le_of_lt left) b orig
    grind
  exact ⟨w,mw,afford rp (by grind),Rat.le_trans right gain⟩


end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
