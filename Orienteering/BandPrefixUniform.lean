import Orienteering.BandPrefixEntry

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
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

theorem peak_witness (es : List (Rat × Rat)) :
    Growth.peak Prod.fst es = 0 ∨ ∃ e ∈ es, Growth.peak Prod.fst es = e.1 := by
  induction es with
  | nil => exact .inl rfl
  | cons e es ih =>
    rw [Growth.peak]
    split
    · rcases ih with eq|⟨z,m,eq⟩
      · exact .inl eq
      exact .inr ⟨z,.tail _ m,eq⟩
    exact .inr ⟨e,.head _,rfl⟩

/-- One physical walk realizes the best guaranteed reward of the table.
The length bound is uniform in the comparison walk. -/
theorem best (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    ∃ w ∈ trial sc I a R x y, ceiling I a R x y ≤ reward I x y w ∧
      length I x y w ≤ I.d x y+2*(beta R/8)+allowance I a x y R := by
  have pos : 0 ≤ allowance I a x y R := by
    have ⟨h,_⟩ := Returns.far_projection rp lim far
    have le := allowance_le rp lim far
    have g : (I.d a y-I.d a x)/4*4 = I.d a y-I.d a x := Rat.div_mul_cancel (by decide)
    grind
  let es := (menu I R x y).filter fun e => decide (e.2 ≤ allowance I a x y R)
  have any : ∃ e ∈ es, ceiling I a R x y ≤ e.1 := by
    rcases peak_witness es with nil|⟨e,m,h⟩
    · have m := row_mem I R x y 0 (.head _)
      refine ⟨_,List.mem_filter.mpr ⟨m,?_⟩,?_⟩
      · apply decide_eq_true
        simp only [Rat.mul_zero,Rat.zero_mul]
        exact pos
      change Growth.peak Prod.fst es ≤ _
      rw [nil]
      exact Program.value_nonneg _ _
    exact ⟨e,m,show Growth.peak Prod.fst es ≤ e.1 by rw [h]; exact Rat.le_refl⟩
  obtain ⟨e,mem,re⟩ := any
  obtain ⟨raw,ok⟩ := List.mem_filter.mp mem
  obtain ⟨w,mw,gain,le⟩ := realize sc rp nd sm lim raw
  have plus {u v t d : Rat} (h : u ≤ v+t) (k : t ≤ d) : u ≤ v+d := by grind
  exact ⟨w,mw,Rat.le_trans re gain,plus le (of_decide_eq_true ok)⟩

theorem uniform (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    ∃ w ∈ trial sc I a R x y, ceiling I a R x y ≤ reward I x y w ∧
      ∀ ys, ¬ Scales.CanSeparate I a R (route x y ys) → Affordable I a R x y ys w := by
  obtain ⟨w,mw,gain,cost⟩ := best sc rp nd sm lim far
  exact ⟨w,mw,gain,fun ys h =>
    spend rp (Returns.blocked_bound h (Rat.le_of_lt rp) (fun _ => Rat.le_refl)) Rat.le_refl cost⟩

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
