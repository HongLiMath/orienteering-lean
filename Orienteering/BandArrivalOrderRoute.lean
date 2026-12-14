import Orienteering.BandArrivalTurn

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

private theorem drop {w b l k u f g n t j : Rat}
    (pos : 0 ≤ l) (lo : u < k) (le : w+b+4*l*(k-u+(f-g))+4*n ≤ t+j) :
    w+b+4*l*(f-g)+4*n ≤ t+j := by
  have a := Rat.mul_nonneg pos (show 0 ≤ k-u by grind)
  grind

/-- The order and the account on the right are computed entirely
from the two rows. In particular no guess of the crossing is needed. -/
theorem order_route (sc : Scales (extra+3) (variationFactor q) E)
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
    ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      length I x y w + total (metric I) H + 4*l*(f r-f l) + 4*extraCost J B fs H ≤
        2*(length I x y xs+beta R/8) + (2*c+3*length J x y (order J x y B H G r)) := by
  intro M J ds B m l r pair H G fs k f low high vs rep tree
  have fixed : B x := mark_start ..
  have last : B y := by simp [B,mark]
  obtain ⟨p,mp,d,md,lo,hi,pre,v,tail,i,split,ins,w,mw,pr,vis,le⟩ :=
    tail_route sc rp nd sm lim sel count l r pair low high x fixed vs rep tree
  have pos := nonneg_rates J B x (ends pair).1

  have pay := uniform_tail (record J B pos).1 split (c:=2*(length I x y xs+beta R/8)+2*c)
    (t:=length I x y w + total (metric I) H + 4*l*(k-lower J d+(f r-f l)) +
      4*extraCost J B fs H) (fun z h => by
        specialize le z h
        grind) fixed last
  rw [Rat.add_assoc (2*(length I x y xs+beta R/8))] at pay
  exact ⟨w,mw,pr,drop pos lo pay⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
