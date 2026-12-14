import Orienteering.BandCommonBill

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
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}

private theorem bounds {w f g h k : Rat} (le : w ≤ min f g) (a : g = h) (b : f ≤ k) :
    w ≤ h ∧ w ≤ k := by
  change w ≤ if f ≤ g then f else g at le
  split at le <;> grind

theorem same_walk (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ ys, Covers J B G ys → Pivot.Links J B G ys ψ C →
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    ∀ z, B z →
    let fs := (Growth.run J B l).periods
    ∀ k, ∃ w ∈ trial sc I a R x y, min (f r) (value J d.1) ≤ reward I x y w ∧
      length I x y w ≤ base J x y B l k +
        bill J fs p.1 vs c + 2*prices fs (across z d.2) - 4*l*(k-lower J d) ∧
      length I x y w ≤ base J x y B l k +
        bill J fs G ys C + 4*l*(f r-k)+8*Param.error J.vertices.length (mesh J x m) := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree p mp d md z fixed fs k
  have root : B x := mark_start ..
  have legal : (zoneOf M B).Legal (steps x y xs) :=
    channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have eq (v) (pos : 0 ≤ v) :
      total (metric J) (rowArcs J x B M ds m v) = total (metric I) (rowArcs J x B M ds m v) := by
    obtain ⟨_,ok,_⟩ := constrained (sel.simultaneous rp lim)
      (Scales.steps_le J nd) legal root pos (cap_bound J x) (Nat.succ_pos m)
    exact paid_edges ok I x
  obtain ⟨w,mw,got,cost⟩ := both_bounds sc rp nd sm lim sel count l r pair
    ys coverY treeY u pin vs rep tree p mp d md z fixed
  refine ⟨w,mw,got,?_⟩
  exact bounds cost
    (left_exact I J x y B M ds m l vs c z p.1 d k (eq l (nonneg_rates J B x (ends pair).1)))
    (right_shift I J y B M ds root pair (any_anchor treeY) C k
      (eq r (nonneg_rates J B x (ends pair).2)))

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
