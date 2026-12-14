import Orienteering.BandArrivalOrderRoute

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

private theorem joint {w a u c d b e l f k t g h j x n : Rat}
    (le : w ≤ min (2*a+2*d-g) u)
    (hi : a ≤ j+e+2*l*(f-k)+2*x)
    (lo : u+h+4*l*(f-t)+4*n ≤ 2*(j+e)+(2*c+3*b)) :
    2*w+h+g+4*l*(k-t)+4*n ≤ 4*(j+e)+(2*c+2*d+3*b+4*x) := by
  change w ≤ if 2*a+2*d-g ≤ u then _ else _ at le
  split at le <;> grind

theorem pair_route (sc : Scales (extra+3) (variationFactor q) E)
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
    f l < k → k ≤ f r →
    ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ ys, Covers J B G ys → Pivot.Links J B G ys ψ C →
    ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      2*length I x y w + total (metric I) H + total (metric I) G +
        4*l*(k-f l) + 4*extraCost J B fs H ≤
        4*(length I x y xs+beta R/8) +
          (2*c+2*C+3*length J x y (order J x y B H G r)+4*((J.vertices.length:Rat)*mesh J x m)) := by
  intro M J ds B m l r pair H G fs k f low high vs rep tree ys repY treeY
  obtain ⟨u,mu,gu,le⟩ := order_route sc rp nd sm lim sel count l r pair low high vs rep tree
  have a := at_comparison rp nd sm lim sel l r pair ys repY
  obtain ⟨w,mw,got,len⟩ := cheaper (right_bound sc rp nd sm lim sel count r (ends pair).2 ys repY treeY)
    ⟨u,mu,gu,(show length I x y u ≤ length I x y u from Rat.le_refl)⟩
  have re : k ≤ min (f r) k := by
    change k ≤ if f r ≤ k then _ else _
    split <;> grind
  simp only [rightBound] at len
  exact ⟨w,mw,Rat.le_trans re got,joint len a le⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
