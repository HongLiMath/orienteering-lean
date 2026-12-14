import Orienteering.BandPrefixRoute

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

private theorem linear_difference {h a l k z p s y : Rat} :
    h+2*(a+l*(k-z)-p-s) = h+2*(a+l*(y-z)-p-s)+2*l*(k-y) := by grind

private theorem direct_payment {d h w b g t s k k₀ l a e u v : Rat}
    (len : d ≤ h) (pay : b ≤ d+e) (aff : g = b+2*l*(k-k₀))
    (left : w+h ≤ 2*g+2*0+t+2*u) (right : w+h ≤ 2*g+2*0+t+2*v)
    (le : u ≤ a) (re : v ≤ s) :
    w ≤ d+2*e+4*l*(k-k₀)+t+2*min a s := by
  change w ≤ _ + 2*(if a ≤ s then a else s)
  split <;> grind

/-- The upper bound depends on the reward after deleting one vertex.
The reward of the right ordinary row and the length of its unused
suffix are absent. The closer endpoint can be selected after deletion. -/
theorem prefix_direct (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    ∀ target, f l < target →
    (∃ p ∈ loop H u front, target ≤ value J (promoted J p.1 p.2 fs)) →
    ∃ p ∈ loop H u front, crosses J fs target p ∧
      ∃ d ∈ views J x y B l p.1 p.2, lower J d < target ∧ target ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
        length I x y w ≤ I.d x y+2*(beta R/8)+4*l*(lower J d-reward I x y [])+
          prior J u front+2*min (J.d x d.2) (J.d y d.2) := by
  intro M J ds B m f l r pair H G fs u pin front back eq target low reach
  have fixed : B x := mark_start ..
  have last : B y := by simp [B,mark]
  have lp := nonneg_rates J B x (ends pair).1
  have hist := (record J B lp).1
  have sel : Selection I a R (route x y xs) [] := ⟨by simp,by simp,.nil⟩
  obtain ⟨rep,len,pay⟩ := endpoint_line rp nd sm lim l lp
  obtain ⟨p,mp,cr,d,md,lo,hi,w,mw,gain,cost⟩ :=
    prefix_route sc rp nd sm lim sel (Nat.zero_le _) l r pair u pin front back eq target low
      reach [x] rep (.start x fixed)
  have affine : line J x y B M ds m l [x] (lower J d) =
      line J x y B M ds m l [x] (reward I x y []) + 2*l*(lower J d - reward I x y []) :=
    linear_difference
  exact ⟨p,mp,cr,d,md,lo,hi,w,mw,gain,
    direct_payment len pay affine (cost x fixed) (cost y last)
      (hist.feasible x d.2) (hist.feasible y d.2)⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
