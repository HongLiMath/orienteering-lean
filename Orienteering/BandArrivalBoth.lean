import Orienteering.BandArrivalSingle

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
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {T : List V} {gs : List (Frame V)}

private theorem actual {w a b c d g h e v t l k f j r p z o s : Rat}
    (le : w ≤ min (2*a+2*c-g) (2*b+2*d+v+2*t-h))
    (hi : a ≤ j+e+2*l*(f-k)+2*r)
    (lo : b = p+2*l*(z-k)) (price : p ≤ j+e)
    (bill : 2*d+v+2*t ≤ o - 4*l*s) :
    w+h+4*l*(k-(z-s)) ≤ 2*(j+e)+o ∧
    w+g ≤ 2*(j+e)+2*c+4*l*(f-k)+4*r := by
  change w ≤ if 2*a+2*c-g ≤ 2*b+2*d+v+2*t-h then _ else _ at le
  split at le <;> grind

def via (J : Instance V) (H F : Pairs V) (z v : V) (c : Rat) :=
  2*c + (total (metric J) F-total (metric J) H) + 4*J.d z v

/-- The lower endpoint of the reward range can move down by the
reward gain of the entire prefix, including the insertion itself. -/
theorem same_route (sc : Scales (extra+3) (variationFactor q) E)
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
    let fs := (Growth.run J B l).periods
    let k := reward I x y xs
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ ys, Covers J B G ys → Pivot.Links J B G ys ψ C →
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    ∀ i v, Insert J B p.1 p.2 i v → v ∈ order J x y B H G r →
    ∀ z, B z → k ≤ value J d.1 → k ≤ f r →
    ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      length I x y w + total (metric I) H + 4*l*(k-(lower J d-gain J fs H p.2)) ≤
        2*(length I x y xs+beta R/8) + via J H p.1 z v c ∧
      length I x y w + total (metric I) G ≤ 2*(length I x y xs+beta R/8) +
        2*C + 4*l*(f r-k) + 4*((J.vertices.length:Rat)*mesh J x m) := by
  intro M J ds B m l r pair H G fs k f ys coverY treeY u pin vs rep tree p mp d md
    i v ins mv z fixed hi high
  obtain ⟨q,mq,pr,_,fee⟩ := contact_line sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  let lb := 2*line J x y B M ds m l vs (lower J d) + 2*c +
    (charge J fs vs p.1 - charge J fs vs H) +
    2*loss (Growth.Completion.keep J p.1 fs) fs d.2 - total (metric I) H
  have below : length I x y q ≤ lb := by unfold lb; grind
  obtain ⟨w,mw,got,len⟩ := cheaper (right_bound sc rp nd sm lim sel count r (ends pair).2 ys coverY treeY)
    ⟨q,mq,pr,below⟩
  have re : k ≤ min (f r) (value J d.1) := by
    change k ≤ if f r ≤ value J d.1 then _ else _
    split <;> assumption
  have base : B x := mark_start ..
  have lp := nonneg_rates J B x (ends pair).1
  have a := at_comparison rp nd sm lim sel l r pair ys coverY
  have b := Rebate.slope J x y B M ds m l vs (lower J d) k
  have h := line_le rp nd sm lim sel l lp vs rep
  have pay := Rat.le_trans (wait_bound ins base y lp md H vs c)
    (single base pair tree mp ins mv fixed md).1
  simp only [rightBound,lb] at len
  unfold contactFee lastFee at pay
  exact ⟨w,mw,Rat.le_trans re got,actual len a b h pay⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
