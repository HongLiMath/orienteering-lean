import Orienteering.BandExpand

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

/-- A comparison of N vertices has at most N-1 steps. A step
either has length at most R, or is at most twice a projection
increase of at most 6R. -/
theorem segment_radius (nn : 0 ≤ R) (small : Strip.Small I a R vs)
    (lim : Strip.Limited I a R vs) :
    ∀ x ∈ vs, ∀ y ∈ vs, I.d x y ≤ (vs.length:Rat)*(12*R) := by
  induction vs with
  | nil => simp
  | cons z zs ih =>
    have sub : List.IsInfix zs (z::zs) := ⟨[z],[],by simp⟩
    have sm := small_segment small sub
    have cap := sub_limit lim sub
    have tail := ih sm cap
    have first : ∀ y ∈ zs, I.d z y ≤ ((z::zs).length:Rat)*(12*R) := by
      intro y m
      cases zs with
      | nil => contradiction
      | cons u us =>
        have pair : (z,u) ∈ Grid.pairs (z::u::us) :=
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,.head _,rfl⟩))
        have adj : I.d z u ≤ 12*R := by
          by_cases bad : Grid.bad I a (z,u)
          · have le : I.d z u ≤ R := lim _ pair bad
            grind
          have := small.1
          simp only [Grid.bad] at bad
          grind
        have got := tail _ (.head _) y m
        have := I.triangle z u y
        rw [List.length_cons,Rat.natCast_add,Rat.add_mul]
        grind
    intro x mx y my
    rcases List.mem_cons.mp mx with rfl|m
    · rcases List.mem_cons.mp my with rfl|k
      · rw [I.diag]; exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
      exact first y k
    rcases List.mem_cons.mp my with rfl|k
    · rw [I.symm]; exact first x m
    have := tail _ m _ k
    rw [List.length_cons,Rat.natCast_add,Rat.add_mul]
    grind

def envelope (I : Instance V) (t : Rat) := (I.vertices.length:Rat)*(12*(131072*t))

theorem scale_eq (R : Rat) : 131072*beta R = R := by
  have := beta_eq R
  have := Scales.outside_eq R
  grind

theorem envelope_bound [DecidableEq V] (nd : vs.Nodup) (nn : 0 ≤ R)
    (small : Strip.Small I a R vs) (lim : Strip.Limited I a R vs) :
    ∀ z ∈ vs, ∀ w ∈ vs, I.d z w ≤ envelope I (beta R) := by
  intro z m w h
  have size := nodup_bound vs I.vertices nd (fun {_} _ => I.complete _)
  rw [envelope,scale_eq]
  exact Rat.le_trans (segment_radius nn small lim z m w h)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) (by grind))

end Orienteering.Discount.Carve.Band.Boundary
