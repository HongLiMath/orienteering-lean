import Orienteering.CarveOuter

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

/-- Fix one pair attaining R for the entire strip. Any midpoint which
orders the two sides must separate this very pair. -/
def Obstructed (I : Instance V) (a : V) (R T : Rat) (vs : List V) :=
  ∀ ls x y rs H L, vs = (ls++[x])++y::rs →
    (∀ w ∈ ls++[x], I.d a w ≤ H) → (∀ w ∈ y::rs, L ≤ I.d a w) →
      2*H ≤ I.d a x + I.d a y → I.d a x + I.d a y < 2*L →
        T ≤ H ∧ 2*(L-T) ≤ R

theorem obstruction (stuck : ¬ Separates I a R vs) :
    ∃ T, Obstructed I a R T vs := by
  have no (ls : List V) (x y : V) (rs : List V) (H L : Rat)
      (e : vs = (ls++[x])++y::rs) (p : ∀ w ∈ ls++[x], I.d a w ≤ H)
      (r : ∀ w ∈ y::rs, L ≤ I.d a w) (h : 2*H ≤ I.d a x + I.d a y)
      (k : I.d a x + I.d a y < 2*L) :
      ¬ (Strip.Hit I a R vs → Strip.Hit I a R (ls++[x]) ∨ Strip.Hit I a R (y::rs)) := by
    intro safe
    apply stuck
    refine ⟨ls,x,y,rs,e,?_,?_,safe⟩
    · intro w m
      have := p w m
      unfold Strip.leftOf
      grind
    intro w m
    have := r w m
    unfold Strip.leftOf
    grind
  by_cases hit : Strip.Hit I a R vs
  · obtain ⟨⟨u,v⟩,m,bad,d⟩ := hit
    refine ⟨I.d a u,?_⟩
    intro ls x y rs H L e p r h k
    have n := no ls x y rs H L e p r h k
    rw [e] at m
    rcases (Strip.pairs_join _ _ (u,v)).mp m with l | b | ⟨l,b⟩
    · exact False.elim (n fun _ => .inl ⟨_,l,bad,d⟩)
    · exact False.elim (n fun _ => .inr ⟨_,b,bad,d⟩)
    have := r v b
    change 2*(I.d a v - I.d a u) < I.d u v at bad
    change I.d u v = R at d
    exact ⟨p u l,by grind⟩
  refine ⟨0,?_⟩
  intro ls x y rs H L e p r h k
  exact False.elim (no ls x y rs H L e p r h k fun hit' => False.elim (hit hit'))

end Orienteering.Discount.Carve.Scales
