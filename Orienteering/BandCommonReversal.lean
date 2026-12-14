import Orienteering.BandCommonSaving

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

theorem reversal (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ t, 0 ≤ t →
    (I.d a y-I.d a x) + Transport.span I qs/2 ≤ total (metric I) (rowArcs J x B M ds m t) := by
  intro M J ds B m t pos
  have legal : (zoneOf M B).Legal (steps x y xs) :=
    channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have paid := (constrained (sel.simultaneous rp lim) (Scales.steps_le J nd) legal
    (mark_start x y x y ds) pos (cap_bound J x) (Nat.succ_pos m)).1
  have reduce {a b c : Rat} (h : 2*a+b ≤ 2*c) : a+b/2 ≤ c := by
    have h : b/2*2 = b := Rat.div_mul_cancel (by decide)
    grind
  exact reduce (paid.reversal I a R (fun e me => lim e (sel.mem e me) (sel.bad e me))
    sel.spaced sel.bad)

def insertion (J : Instance V) (fs : List (Frame V)) (H F : Pairs V)
    (vs : List V) (c : Rat) (z v : V) :=
  2*c+(charge J fs vs F-charge J fs vs H)+2*prices fs (across z v)

theorem move {a b g h d e u f k j x y t w : Rat}
    (low : u < k) (high : k ≤ f) (l : d ≤ h) (r : d ≤ g) (round : x ≤ e)
    (cost : (f-k)*(h-2*a-j-2*y)+(k-u)*(g-2*b-4*x) ≤
      (f-u)*(2*(t+e)-w)) :
    (f-u)*(w+d-2*t-2*e) ≤ (f-k)*(2*a+j+2*y)+(k-u)*(2*b+4*e) := by
  have nn : 0 ≤ f-k := by grind
  have np : 0 ≤ k-u := by grind
  have hl := Rat.mul_le_mul_of_nonneg_left l nn
  have hr := Rat.mul_le_mul_of_nonneg_left r np
  have he := Rat.mul_le_mul_of_nonneg_left round np
  grind

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
