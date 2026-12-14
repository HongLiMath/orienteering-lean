import Orienteering.GapList

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}


/-- An internal side consists of the whole half-line up to the far
edge of its band. It suffices to control distances *in* the band.
Use the negative projection for right sides. -/
def Band (I : Instance V) (es : Pairs V) (p : V → Rat) (x : V) (side : V → Bool) (β : Rat) :=
  (∀ v, side v ↔ p v ≤ p x + 5*β) ∧
  (∀ u v, (u,v) ∈ es ∨ (v,u) ∈ es → p x + 5*β < p v → p x - 5*β ≤ p u) ∧
  (∀ u, p x - 5*β ≤ p u → p u ≤ p x + 5*β → I.d x u ≤ 500*β)

def Portal (I : Instance V) (es : Pairs V) (p : V → Rat) (x : V) (side : V → Bool) (β pay : Rat) :=
  ((∀ u, side u ↔ u = x) ∧ pay = 0) ∨ (Band I es p x side β ∧ pay = 505*β)

variable {side : V → Bool} {β w : Rat}

omit [DecidableEq V]
theorem center (pos : 0 ≤ β) (portal : Portal I es p x side β w) : side x := by
  rcases portal with ⟨s,_⟩ | ⟨⟨s,_⟩,_⟩
  · exact (s _).mpr rfl
  exact (s _).mpr (by grind)

theorem border (pos : 0 ≤ β) (portal : Portal I es p x side β w) (m : side u) :
    p u ≤ p x + 5*β := by
  rcases portal with ⟨s,_⟩ | ⟨⟨s,_⟩,_⟩
  · rw [(s _).mp m]; grind
  exact (s _).mp m

theorem contact (portal : Portal I es p x side β w) (m : side u)
    (touch : p x - 5*β ≤ p u ∨
      ∃ v, ((u,v) ∈ es ∨ (v,u) ∈ es) ∧ ¬ side v) :
    I.d x u + p u - p x ≤ w := by
  rcases portal with ⟨s,rfl⟩ | ⟨⟨s,noJump,near⟩,rfl⟩
  · rw [(s _).mp m,I.diag]; grind
  have upper := (s _).mp m
  have lower : p x - 5*β ≤ p u := by
    rcases touch with lower | ⟨v,e,out⟩
    · exact lower
    have fail := fun le => out ((s _).mpr le)
    exact noJump _ _ e (by grind)
  have := near u lower upper
  grind

theorem exit_edge (on : onPath (part g es) u) (m : side u)
    (which : side = g.low ∨ side = g.high) :
    ∃ v, ((u,v) ∈ es ∨ (v,u) ∈ es) ∧ ¬side v := by
  obtain ⟨⟨a,b⟩,l,h⟩ := on
  obtain ⟨e,t⟩ := List.mem_filter.mp l
  simp only [usable,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp] at t
  rcases h with rfl | rfl
  · exact ⟨b,.inl e,by rcases which with rfl | rfl <;> grind⟩
  exact ⟨a,.inr e,by rcases which with rfl | rfl <;> grind⟩

theorem separate (pos : 0 ≤ β) (a : Band I es (fun v => -p v) g.r g.high β)
    (b : Band I es p k.l k.low β) (order : p g.r ≤ p k.l) : Apart es g k := by
  rintro ⟨u,v⟩ m step hit
  have x := a.2.1 u v (.inl m)
  have y := a.2.1 v u (.inr m)
  have l : k.low u = true ↔ p u ≤ p k.l + 5*β := b.1 u
  have r : k.low v = true ↔ p v ≤ p k.l + 5*β := b.1 v
  have j := a.1 u
  have i := a.1 v
  simp only [usable,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp] at step hit
  by_cases hu : g.high u
  · have nv : ¬ g.high v := by have := hit.2 hu; simp [this]
    have lt : -p g.r + 5*β < -p v := by have out := fun z => nv (i.mpr z); grind
    have lo := x lt
    have ku := l.mpr (by grind)
    have kv := r.mpr (by grind)
    exact Bool.noConfusion ((step.1 ku).symm.trans kv)
  have lt : -p g.r + 5*β < -p u := by have out := fun z => hu (j.mpr z); grind
  have lo := y lt
  have ku := l.mpr (by grind)
  have kv := r.mpr (by grind)
  exact Bool.noConfusion ((step.1 ku).symm.trans kv)


end Gap

end Orienteering.Discount
