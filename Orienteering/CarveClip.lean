import Orienteering.CarveChart

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

namespace Chart
variable (c : Chart V) [DecidableEq V] {u v w : V}

omit [DecidableEq V] in
theorem near (u : V) : c.I.d c.x (c.point u) ≤ c.B := by
  rw [point]
  split
  · next h => exact of_decide_eq_true h
  rw [c.I.diag]; exact c.nn

omit [DecidableEq V] in
theorem inside (cu : c.I.d c.x u ≤ c.B) : c.point u = u := by
  simp [point,retain,cu]

theorem proj_of (cu : c.I.d c.x u ≤ c.B) :
    c.proj u = c.height + c.I.d c.a u - c.I.d c.a c.x := by
  rw [proj,c.inside cu]
  split
  · next eq =>
    subst u
    rw [c.I.symm] at cu
    rw [height,if_pos cu,c.I.diag]
    grind
  rfl

theorem same (l : c.I.d c.x u ≤ c.B) (r : c.I.d c.x v ≤ c.B) :
    c.metric.d u v = c.I.d u v := by
  have a := c.I.triangle c.a u v
  have b := c.I.triangle c.a v u
  rw [c.I.symm v u] at b
  change c.cost u v = _
  simp only [cost,c.inside l,c.inside r,c.proj_of l,c.proj_of r]
  apply if_pos
  unfold Prune.Trim.gap
  split <;> grind

theorem offset (cu : c.I.d c.x u ≤ c.B) :
    c.metric.d c.a u = c.height + c.I.d c.a u - c.I.d c.a c.x := by
  by_cases m : c.I.d c.x c.a ≤ c.B
  · rw [c.same m cu,height,if_pos (by rwa [c.I.symm])]
    grind
  have h : c.height = 2*c.B := by rw [height,if_neg (by rwa [c.I.symm])]
  have a : c.point c.a = c.x := by simp [point,retain,m]
  have b : c.proj c.a = 0 := by simp [proj]
  have tri := c.I.triangle c.a u c.x
  rw [c.I.symm u c.x] at tri
  change c.cost c.a u = _
  simp only [cost,b,c.proj_of cu,a,c.inside cu,h]
  have := c.nn
  unfold Prune.Trim.gap
  split <;> split <;> grind

theorem range (v : V) : 0 ≤ c.proj v ∧ c.proj v ≤ 3*c.B := by
  have := c.near v
  have := c.nn
  have := c.I.nonneg c.a (c.point v)
  have tri := c.I.triangle c.a (c.point v) c.x
  rw [c.I.symm (c.point v) c.x] at tri
  have := c.I.triangle c.a c.x (c.point v)
  rw [proj,height]
  split
  · grind
  split <;> grind

theorem diameter (u v : V) : c.metric.d u v ≤ 3*c.B := by
  have l := c.near u
  have r := c.near v
  have tri := c.I.triangle (c.point u) c.x (c.point v)
  rw [c.I.symm _ c.x] at tri
  have := c.nn
  obtain ⟨l₁,l₂⟩ := c.range u
  obtain ⟨r₁,r₂⟩ := c.range v
  change c.cost u v ≤ _
  unfold cost Prune.Trim.gap
  dsimp only
  split <;> split <;> grind

end Chart

end Orienteering.Discount.Carve
