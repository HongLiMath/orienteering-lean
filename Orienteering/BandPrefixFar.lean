import Orienteering.BandPrefixSpend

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

open Growth.Completion.Restricted.Series.Landmarks
omit [DecidableEq V] in
theorem long_projection (pos : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 14*R < I.d x z) :
    6*R ≤ I.d a y-I.d a x := by
  obtain ⟨z,m,d⟩ := far
  have m' : z ∈ xs++[y] := by
    rcases List.mem_cons.mp m with rfl|h
    · rw [I.diag] at d
      grind
    exact h
  have f : ¬ Grid.bad I a (x,z) := by
    intro t
    have k := lim (x,z) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨z,m',rfl⟩))) t
    change I.d x z ≤ R at k
    grind
  have b := Strip.left_bound (Rat.le_of_lt pos) (Strip.limit_right
    (xs:=[x]) (ys:=xs++[y]) lim) m'
  change ¬ 2*(I.d a z - I.d a x) < I.d x z at f
  grind

omit [DecidableEq V] in
theorem far_fourteen (rp : 0 < R) (far : ∃ z ∈ route x y xs,
    (settingFor radiusFactor chosen.fineDepth R).width < I.d x z) :
    ∃ z ∈ route x y xs, 14*R < I.d x z := by
  obtain ⟨z,m,gt⟩ := far
  have le : 14 ≤ radiusFactor + 1 := by decide
  have mul := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) (Rat.le_of_lt rp)
  have b : 14*R ≤ (settingFor radiusFactor chosen.fineDepth R).width := mul
  exact ⟨z,m,by grind⟩


omit [DecidableEq V] in
theorem full_allowance (rp : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, (settingFor radiusFactor chosen.fineDepth R).width < I.d x z) :
    3*((I.d a y-I.d a x)/4) ≤ allowance I a x y R :=
  allowance_long rp lim (far_six rp far) (long_projection rp lim (far_fourteen rp far))

/-- The very same geometric credit is available for ordinary rows. -/
theorem spend_row (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ r ∈ rates J B x m, 4*r*(f r-reward I x y []) ≤ allowance I a x y R →
    ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ f r ≤ reward I x y w := by
  intro M J ds B m f r mem pay
  obtain ⟨w,mw,re,le⟩ := unaugmented sc rp nd sm lim r mem
  have shift {i j u v : Rat} (h : i ≤ j+u+v) : i ≤ j+v+u := by grind
  exact ⟨w,mw,spend rp geom pay (shift le),re⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
