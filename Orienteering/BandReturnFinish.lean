import Orienteering.BandReturnLate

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

open Program Growth.Completion.Restricted.Series.Landmarks

/-- Even if both the flow and the forest change, a rise of the
unaugmented row below this price has an affordable actual witness. -/
theorem first_range (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (blocked : ¬ Scales.CanSeparate I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    (∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ f 0 ≤ reward I x y w) ∧
    ∀ l r, Consecutive (rates J B x m) l r →
      4*r*(f r-reward I x y []) ≤ (I.d a y-I.d a x)/4 →
      ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ f r ≤ reward I x y w := by
  intro M J ds B m f
  have geo := Returns.blocked_bound blocked (Rat.le_of_lt rp) (fun _ => Rat.le_refl)
  have low := low_row sc rp nd sm lim geo far
  refine ⟨low 0 (.head _) ?_,fun l r pair => low r (ends pair).2⟩
  rw [Rat.mul_zero,Rat.zero_mul]
  have le := (Returns.far_projection rp lim far).1
  have eq : (I.d a y-I.d a x)/4*4 = I.d a y-I.d a x := Rat.div_mul_cancel (by decide)
  grind

def LateAccounts (I : Instance V) :=
  ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
  ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
    AllLight I a R radiusFactor chosen.fineDepth (route a b o) →
  ∀ x y xs i j, List.IsInfix (route x y xs) (route a b o) →
    Strip.Small I a R (route x y xs) →
    (¬ Strip.Limited I a (Scales.outside R) (route x y xs)) →
    (¬ Scales.CanSeparate I a R (route x y xs)) →
    Strip.past I a i ⊆ Strip.past I a j → Strip.Inside I a i j (route x y xs) →
    (∃ z ∈ route x y xs, (settingFor radiusFactor chosen.fineDepth R).width < I.d x z) →
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Late J a x y R (targetSaving J a R x y xs)

theorem from_late (h : LateAccounts I) : ReturnAccounts I := by
  intro a b ne o nd back R rad light x y xs i j seg sm small stuck nest inside far
  let J := Cuts.muted I (Scales.regionMask I a i j)
  have p := h a b ne o nd back R rad light x y xs i j
    seg sm small stuck nest inside far
  have rp := (Grid.Maximum.guessed I rad).2
  have le := late_grid (I:=J) rp (sub_limit rad.bound seg) (far_six (I:=J) rp far) p
  exact ⟨[],(Band.listed J x y (Nat.zero_le _)).1,⟨by simp,by simp,.nil⟩,Nat.zero_le _,le⟩

theorem late_records (h : LateAccounts I) : Program.Records I (engine I) (Grid.size I) :=
  return_records (from_late h)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
