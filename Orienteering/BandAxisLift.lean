import Orienteering.GrowthCaps
import Orienteering.WindowOptions

namespace Orienteering.Discount.Window
open DP Growth
variable {V : Type} {I : Instance V} {p : V → Rat} {l r : V}
  {zs ds : List (V × V)} {R : Rat}

/-- Only the proof uses the additional vertex. The computation and
the balance equations keep exactly their original vertex set. -/
def liftDist (I : Instance V) (f : V → Rat) : Option V → Option V → Rat
  | none, none => 0
  | some x, none | none, some x => f x
  | some x, some y => I.d x y

theorem lift_axis (I : Instance V) (a : V) (lip : ∀ x y, p y - p x ≤ I.d x y) :
    ∃ (J : Instance (Option V)) (c : Rat),
      (∀ x y, J.d (some x) (some y) = I.d x y) ∧
      ∀ x, J.d none (some x) = p x + c := by
  let c := 2 * radius I a - p a
  let f := fun u => p u + c
  have big (u : V) : I.d a u ≤ f u := by
    have h : I.d a u ≤ radius I a := peak_ge _ (I.complete u)
    have w := lip u a
    rw [I.symm u a] at w
    unfold f c
    grind
  have nn (u : V) := Rat.le_trans (I.nonneg a u) (big u)
  have tri (x y : V) : I.d x y ≤ f x + f y := by
    have l := big x
    have r := big y
    have k := I.triangle x a y
    rw [I.symm x a] at k
    grind
  have near (x y : V) : f y ≤ f x + I.d x y := by
    have k := lip x y
    unfold f
    grind
  refine ⟨⟨none :: I.vertices.map some,?_,?_,liftDist I f,?_,?_,?_,?_,
    fun _ => 0,fun _ => Rat.le_refl⟩,c,fun _ _ => rfl,fun _ => rfl⟩
  · exact List.nodup_cons.mpr ⟨by simp,I.once.map some (by intro x y ne e; exact ne (Option.some.inj e))⟩
  · rintro (_|u) <;> simp [I.complete]
  · rintro (_|u)
    · rfl
    exact I.diag u
  · rintro (_|u) (_|v) <;> simp only [liftDist] <;> first | rfl | exact I.symm u v
  · rintro (_|u) (_|v) <;> simp only [liftDist] <;> first | exact Rat.le_refl | exact nn _ | exact I.nonneg _ _
  rintro (_|u) (_|v) (_|w) <;> simp only [liftDist]
  · rw [Rat.zero_add]; exact Rat.le_refl
  · rw [Rat.zero_add]; exact Rat.le_refl
  · have := nn v; grind
  · exact near v w
  · rw [Rat.add_zero]; exact Rat.le_refl
  · exact tri u w
  · rw [I.symm u v,Rat.add_comm]; exact near v u
  exact I.triangle u v w

end Orienteering.Discount.Window
