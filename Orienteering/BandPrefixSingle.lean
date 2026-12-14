import Orienteering.BandPrefixPaths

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

private theorem view_difference {h a l k z p s y : Rat} :
    h+2*(a+l*(k-z)-p-s) = h+2*(a+l*(y-z)-p-s)+2*l*(k-y) := by grind

private theorem one_view_payment {d h w b g t s k k₀ l a e u v : Rat}
    (len : d ≤ h) (pay : b ≤ d+e) (aff : g = b+2*l*(k-k₀))
    (left : w+h ≤ 2*g+2*0+t+2*u) (right : w+h ≤ 2*g+2*0+t+2*v)
    (le : u ≤ a) (re : v ≤ s) :
    w ≤ d+2*e+4*l*(k-k₀)+t+2*min a s := by
  change w ≤ _ + 2*(if a ≤ s then a else s)
  split <;> grind


/-- A single view gives a lower bound on the achievable reward without
any knowledge of the quota. It can be used even when another view on
the same insertion would be too expensive. -/
theorem single_view (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    ∀ p ∈ loop H u front, ∀ d ∈ views J x y B l p.1 p.2,
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
        (∀ z ∈ d.1, M z → z ∈ route x y w) ∧
        length I x y w ≤ I.d x y+2*(beta R/8)+leafFee I J x y u l front d := by
  intro M J ds B m l r pair H G u pin front back eq p mp d md
  have fixed : B x := mark_start ..
  have last : B y := by simp [B,mark]
  have lp := nonneg_rates J B x (ends pair).1
  have hist := (record J B lp).1
  have sel : Selection I a R (route x y xs) [] := ⟨by simp,by simp,.nil⟩
  obtain ⟨rep,len,pay⟩ := endpoint_line rp nd sm lim l lp
  have legal : (zoneOf M B).Legal (steps x y xs) :=
    channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have paired := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed lp (cap_bound J x) (Nat.succ_pos m)).1
  have det := prior_le (vs:=front) (F:=p.1) (G:=p.2) hist (rep.paths paired) pin (rep u pin) mp
  have whole : p ∈ changes J x y B M ds m l r u := by
    change p ∈ loop H u (order J x y B H G r)
    rw [eq]
    exact loop_sub H u front back mp
  obtain ⟨w,mw,gain,vis,bill⟩ := Prefix.line_visits sc rp nd sm lim sel (Nat.zero_le _)
    l r pair u pin [x] rep (.start x fixed) p whole d md
  have affine : line J x y B M ds m l [x] (lower J d) =
      line J x y B M ds m l [x] (reward I x y []) + 2*l*(lower J d - reward I x y []) :=
    view_difference
  have add {a b c d e : Rat} (h : a ≤ b+c+d) (k : c ≤ e) : a ≤ b+e+d := by grind
  have assoc {a b c d e : Rat} (h : a ≤ b+c+d+e) : a ≤ b+(c+d+e) := by grind
  exact ⟨w,mw,gain,vis,assoc (one_view_payment len pay affine
    (add (bill x fixed) det) (add (bill y last) det) (hist.feasible x d.2) (hist.feasible y d.2))⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
