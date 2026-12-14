import Orienteering.GapContact

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}


variable {β wl wr : Rat}

theorem ready (pos : 0 ≤ β) (lip : ∀ u v, p v - p u ≤ I.d u v)
    (order : ∀ v, g.low v → g.high v → p g.l - 5*β ≤ p v ∧ p v ≤ p g.r + 5*β)
    (left : Portal I es p g.l g.low β wl)
    (right : Portal I es (fun v => -p v) g.r g.high β wr)
    (path : Link I (H ++ es) g.l g.r) (virtual : ∀ e ∈ H, ¬ usable g e) :
    Ready I g es (p g.r - p g.l - wl - wr) := by
  refine ⟨crossing path (center pos left) (center pos right) virtual,?_⟩
  intro u v a b c
  have cl : I.d g.l u + p u - p g.l ≤ wl := by
    apply contact left a
    by_cases eq : u = v
    · subst v; exact .inl (order u a b).1
    exact .inr (exit_edge (in_edges c eq) a (.inl rfl))
  have cr : I.d g.r v + -p v - -p g.r ≤ wr := by
    apply contact right b
    by_cases eq : v = u
    · left; subst v; have := (order u a b).2; grind
    exact .inr (exit_edge (in_edges (I := I) (es := part g es) c.symm eq) b (.inr rfl))
  rw [I.symm v g.r]
  have := lip u v
  grind

def gain (p : V → Rat) (wl wr : Slot V → Rat) (g : Slot V) :=
  p g.r - p g.l - wl g - wr g

structure Geometry (I : Instance V) (H es : Pairs V) (p : V → Rat) (β : Rat)
    (wl wr : Slot V → Rat) (gs : List (Slot V)) : Prop where
  pos : 0 ≤ β
  lip : ∀ u v, p v - p u ≤ I.d u v
  /-- When the two chosen sides meet, their common vertex must be
  within the two bands. A side fixed at an endpoint can be a singleton. -/
  order : ∀ g ∈ gs, ∀ v, g.low v → g.high v → p g.l - 5*β ≤ p v ∧ p v ≤ p g.r + 5*β
  low : ∀ g ∈ gs, Portal I es p g.l g.low β (wl g)
  high : ∀ g ∈ gs, Portal I es (fun v => -p v) g.r g.high β (wr g)
  outside : ∀ g ∈ gs, ∀ e ∈ H, ¬ usable g e
  between : gs.Pairwise (fun g k => Band I es (fun v => -p v) g.r g.high β ∧
    Band I es p k.l k.low β ∧ p g.r ≤ p k.l)

variable {L R : Slot V → Rat}

theorem saving (geo : Geometry I H es p β L R gs)
    (reach : ∀ g ∈ gs, Link I (H ++ es) g.l g.r) :
    Shift es (repair I es gs) gs ∧
    total (metric I) (repair I es gs) + total (gain p L R) gs ≤ total (metric I) es := by
  apply repair_spec
  · intro g m
    exact ready geo.pos geo.lip (geo.order g m) (geo.low g m) (geo.high g m)
      (reach g m) (geo.outside g m)
  exact geo.between.imp (fun a => separate geo.pos a.1 a.2.1 a.2.2)

omit [DecidableEq V] in
theorem band_of_no_jump (pos : 0 ≤ β) {side : V → Bool}
    (half : ∀ v, side v ↔ p v ≤ p x + 5*β)
    (deleted : ∀ u v, (u,v) ∈ es ∨ (v,u) ∈ es → p u < p x - β → p v ≤ p x + β)
    (near : ∀ u, p x - 5*β ≤ p u → p u ≤ p x + 5*β → I.d x u ≤ 500*β) :
    Band I es p x side β := by
  refine ⟨half,?_,near⟩
  intro u v e hi
  by_cases bad : p u < p x - β
  · have := deleted _ _ e bad
    grind
  grind


end Gap

end Orienteering.Discount
