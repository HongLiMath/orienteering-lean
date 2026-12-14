import Orienteering.BandSourceRegular
import Orienteering.BandFlowGain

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

variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

/-- The tests retain the full length of the computed flow. The
comparison enters only through its quota and the selected reversals. -/
def Necessary (I J : Instance V) (a x y : V) (M : V → Bool) (qs : List (V × V))
    (m : Nat) (goal : Rat) :=
  let ds := requests x y qs
  let B := mark x y x y ds
  let Z := zoneOf M B
  let f := level J B x Z ds (m+1)
  ∀ r ∈ rates J B x m,
    let fs := (Growth.run J B r).periods
    let H := arcs (solve J x B r Z ds (m+1))
    Paired ds (solve J x B r Z ds (m+1)) ∧
    Transport.span I qs/8 + 3*(apartSpan I J x y qs H/2) ≤ remaining I a x y qs H ∧
    ∀ vs, Covers J B H vs →
    let C := prices fs (met (members vs))
    (goal ≤ f r → ∀ l, l = r ∨ Consecutive (rates J B x m) l r →
      remaining I a x y qs H < 4*l*(f r-goal) + 4*(C-time fs)) ∧
    (f r < goal → ∀ rule ∈ rules H fs, goal ≤ value J (larger J H fs rule) →
      remaining I a x y qs H < 4*C)

private theorem regular_gap {g t b w d s e p h : Rat}
    (margin : s+6*(t/8)+g/8 ≤ g/2) (fail : 2*b < w+d+s)
    (bill : w+h ≤ 2*b+e+p+6*(t/8)) : g/8+(h-d-g/2) < e+p := by grind

private theorem quota_gap {g t b w d s e p f h : Rat}
    (margin : s+6*(t/8)+g/8 ≤ g/2) (fail : 2*b < w+d+s)
    (bill : w+h ≤ 2*b+4*e*0+p+2*f)
    (small : f ≤ t/8) (nn : 0 ≤ t/8) : g/8+(h-d-g/2) < p := by grind

theorem necessary (fail : Deficit sc I a R x y xs) (rp : 0 < R)
    (nd : (route x y xs).Nodup) (sm : Strip.Small I a R (route x y xs))
    (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
    let M := disk I x (beta R)
    Necessary I (focused I x M) a x y M qs (ticks I.vertices.length)
      (reward I x y xs) := by
  intro M
  let t := beta R
  let m := ticks I.vertices.length
  let J := focused I x M
  have nn := (beta_small rp).1
  have nn8 : 0 ≤ t/8 := by
    have := Rat.div_mul_cancel (a:=beta R) (b:=8) (by decide)
    unfold t
    grind
  have goal := margin rp small big
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have bad := shortfall fail rp
  unfold Necessary
  intro ds B Z f r mem fs H
  have pos := nonneg_rates J B x mem
  have fixedX : B x := mark_start ..
  have legal : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨pair,ok,pay,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixedX pos (cap_bound J x) (Nat.succ_pos m)
  have via := apart_gain I J pair (R:=R)
    (fun e me => lim e (sel.mem e me) (sel.bad e me)) sel.spaced sel.bad
  refine ⟨pair,via,?_⟩
  intro vs rep C
  constructor
  · intro high l option
    have adj : ∃ η, Adjacent J l r (cap J x) η ∧ (J.vertices.length:Rat)*η ≤ t/8 := by
      rcases option with rfl|pair
      · exact ⟨0,⟨Rat.le_refl,Rat.le_refl,fun z => by rw [Rat.add_zero]; exact Rat.le_refl⟩,
          by rw [Rat.mul_zero]; exact nn8⟩
      exact ⟨_,adjacent J B x m pair,grid I x nn⟩
    obtain ⟨η,ok,le⟩ := adj
    obtain ⟨w,mw,re,len⟩ := regular rp nd sm lim sel count r mem l η ok le vs rep
    exact regular_gap goal (bad w mw (Rat.le_trans high re)) len
  intro low rule mr high
  have err := error I nn fixedX pos Z ds
  obtain ⟨w,mw,re,len⟩ := quota sel all pair rep pos _ ok pay rule mr _ low high
  have inc : w ∈ table I x y M (m+1) m (extra/2+1) := by
    refine List.mem_flatMap.mpr ⟨ds,(Band.listed I x y count).2,?_⟩
    unfold series
    dsimp only
    rw [if_pos (legal_ds sel all B)]
    exact List.mem_flatMap.mpr ⟨r,mem,mw⟩
  rw [show reward I x y xs - reward I x y xs = 0 by grind] at len
  exact quota_gap goal (bad w inc re) len err nn8

end Whole

end Orienteering.Discount.Carve.Band.Boundary
