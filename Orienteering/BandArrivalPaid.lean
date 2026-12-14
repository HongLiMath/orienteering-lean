import Orienteering.BandArrivalRoom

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

variable {ps : List (Pairs V × Pairs V)} {Q : Pairs V × Pairs V → Prop} {N b₀ : Rat}

/-- Test a family of insertions using only their detour, inactive
times and visible rewards. The activation term is paid collectively. -/
theorem paid_route (sc : Scales (extra+3) (variationFactor q) E)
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
    let k := reward I x y xs
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ b₀, let saving := targetSaving I a R x y xs
    let good := roomy I J B a x y H c l R k saving b₀
    let ps := changes J x y B M ds m l r u
    (∃ p ∈ ps, good p) →
    budget J B x m l r H G ≤ (factor good ps-1)*b₀ →
    ContactOffer I a x y R k saving qs ∧ Success sc I a R x y xs := by
  intro M J ds B m l r pair H G k u pin vs rep tree b₀ saving good ps hit amount
  have fixed : B x := mark_start ..
  obtain ⟨p,mp,⟨i,v,ins,d,md,hi,room⟩,bound⟩ :=
    spend (G:=G) (y:=y) (Q:=good) (b₀:=b₀) fixed pin pair tree hit amount
  have le := wait_bound ins fixed y (nonneg_rates J B x (ends pair).1) md H vs c
  have add {a b c d f t : Rat} (ok : a+b+4*t ≤ f) (i : c ≤ d)
      (j : d ≤ b+4*t) : a+c ≤ f := by grind
  have pay := add room le (bound i v ins)
  exact ⟨⟨l,r,pair,u,pin,vs,φ,c,rep,tree,p,mp,d,md,hi,.inl pay⟩,
    contact_left sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md hi pay⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
