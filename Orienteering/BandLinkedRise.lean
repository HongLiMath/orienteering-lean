import Orienteering.BandLinkedOffers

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


/-- It suffices to check one endpoint of the common reward range.
The last deletion gives a lower endpoint. The right ordinary solution
and all other views are also available at this endpoint. -/
def Patches (I J : Instance V) (a x y : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (R saving l r : Rat) :=
  let f := level J B x (zoneOf M B) ds (m+1)
  ∃ u, B u ∧
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
      let lo := max (f l) (lower J d)
      let hi := min (f r) (value J d.1)
      lo < hi →
      ∃ b, (Linked I J a x y B M ds m R saving l r b ∨
        Available I J a x y B M ds m R saving l r b) ∧ b.pays l lo ∧ hi ≤ b.upper

omit [DecidableEq V] in
theorem extend_price {b : Offer} {lo hi g : Rat} (pay : b.pays l lo)
    (nn : 0 ≤ l) (cap : hi ≤ b.upper) (low : lo < g) (high : g ≤ hi) :
    b.pays l g := by
  have le := Rat.mul_le_mul_of_nonneg_left (show b.base-g ≤ b.base-lo by grind)
    (Rat.mul_nonneg (by decide : (0:Rat) ≤ 4) nn)
  have fee := pay.2
  exact ⟨Rat.le_trans high cap,by grind⟩

omit [DecidableEq V] in
theorem overlap {i j t w g : Rat} (il : i < g) (jr : g ≤ j) (tl : t < g) (wr : g ≤ w) :
    max i t < g ∧ g ≤ min j w ∧ max i t < min j w := by
  change (if i ≤ t then t else i) < g ∧ g ≤ (if j ≤ w then j else w) ∧
    (if i ≤ t then t else i) < (if j ≤ w then j else w)
  split <;> split <;> grind

theorem patched (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    f l < reward I x y xs → reward I x y xs ≤ f r →
    Patches I J a x y B M ds m R (targetSaving I a R x y xs) l r →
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
  obtain ⟨b,mem,ok,ceil⟩ := patch p mp d md strict
  have pay := extend_price ok lp ceil left right
  rcases mem with new|old
  · exact of_linked sc rp nd sm lim sel count l r pair b new pay
  exact of_offer sc rp nd sm lim sel count l r pair b old pay

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
