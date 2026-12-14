import Orienteering.BandPivotCross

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


open Transport

theorem room (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l, 0 ≤ l →
    let H := rowArcs J x B M ds m l
    Paired ds (solve J x B l (zoneOf M B) ds (m+1)) ∧
    targetSaving I a R x y xs + 6*(beta R/8) + (I.d a y-I.d a x) +
      (Transport.span I qs/8 + 3*(apartSpan I J x y qs H/2)) ≤ total (metric I) H := by
  intro M J ds B m l pos H
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have legal : (zoneOf M B).Legal (steps x y xs) := channel_steps all
  have paired := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal (mark_start x y x y ds) pos (cap_bound J x) (Nat.succ_pos m)).1
  have gain := apart_gain I J paired (R:=R)
    (fun e me => lim e (sel.mem e me) (sel.bad e me)) sel.spaced sel.bad
  have cap := margin rp small big
  refine ⟨paired,?_⟩
  change _ + 3*(apartSpan I J x y qs H/2) ≤ remaining I a x y qs H at gain
  unfold remaining at gain
  grind

def reserve (I J : Instance V) (x y : V) (qs H : Pairs V) :=
  Transport.span I qs/8 + 3*(apartSpan I J x y qs H/2)

theorem ordinary_paid (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ l r, r ∈ rates J B x m → (l = r ∨ Consecutive (rates J B x m) l r) →
    reward I x y xs ≤ f r →
    let H := rowArcs J x B M ds m r
    ∀ vs c, Covers J B H vs → TreeCost J B vs c →
    2*c + 4*l*(f r - reward I x y xs) ≤ reserve I J x y qs H →
    Success sc I a R x y xs := by
  intro M J ds B m f l r mem pair high H vs c rep tree ok
  have nn := nonneg_rates J B x mem
  have bound := (room rp nd sm lim sel small big r nn).2
  have price := tree.bound (record J B nn).1
  apply regular_success sc rp nd sm lim sel count l r mem pair vs rep
  refine ⟨high,?_⟩
  unfold reserve at ok
  simp only [regularOffer]
  dsimp only [M,J,ds,B,m,H,f] at ok price ⊢
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
