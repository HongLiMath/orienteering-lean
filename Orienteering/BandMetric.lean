import Orienteering.BandCross

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}


theorem flip (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t) (u v : V) :
    distance I p z t u v ≤ distance I p z t v u := by
  by_cases h : allowed p z t (v,u)
  · unfold distance
    rw [swap p z t u v,if_pos h,if_pos h,I.symm u v]
    exact Rat.le_refl
  let w := gate I p z t v u
  have ok := via_gate I (gate_close (I:=I) (p:=p) (z:=z) (u:=v) (v:=u) nn) u v
  refine Rat.le_trans ok ?_
  rw [distance,if_neg h]
  unfold fee
  rw [I.symm u,I.symm _ v,Rat.add_comm]
  exact Rat.le_refl

theorem triangle (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t) (u x v : V) :
    distance I p z t u v ≤ distance I p z t u x + distance I p z t x v := by
  have a := lower I p z t u x
  have b := lower I p z t x v
  by_cases h : allowed p z t (u,v)
  · rw [distance,if_pos h]
    have := I.triangle u x v
    grind
  by_cases l : allowed p z t (u,x)
  · by_cases r : allowed p z t (x,v)
    · have := via_gate I (middle h l r) u v
      unfold fee at this
      grind
    have w : close p z t (gate I p z t x v) := gate_close nn
    apply Rat.le_trans (via_gate I w u v)
    have := I.triangle u x (gate I p z t x v)
    rw [show distance I p z t x v = fee I x v (gate I p z t x v) from if_neg r]
    unfold fee
    grind
  have w : close p z t (gate I p z t u x) := gate_close nn
  apply Rat.le_trans (via_gate I w u v)
  have := I.triangle (gate I p z t u x) x v
  rw [show distance I p z t u x = fee I u x (gate I p z t u x) from if_neg l]
  unfold fee
  grind

def metricAt (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (nn : 0 ≤ t) : Instance V :=
  { I with
    d := distance I p z t
    diag := fun u => by
      have h : allowed p z t (u,u) := by simp [allowed]; grind
      rw [distance,if_pos h,I.diag]
    symm := fun u v => Rat.le_antisymm (flip I p z nn u v) (flip I p z nn v u)
    nonneg := fun u v => Rat.le_trans (I.nonneg u v) (lower I p z t u v)
    triangle := triangle I p z nn }

theorem same (I : Instance V) (nn : 0 ≤ t) (h : allowed p z t (u,v)) :
    (metricAt I p z t nn).d u v = I.d u v := if_pos h

theorem expand (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t) (e : V × V) :
    Gap.Realizable (metricAt I p z t nn) (allowed p z t) 2 e := by
  obtain ⟨u,v⟩ := e
  by_cases h : allowed p z t (u,v)
  · refine ⟨[(u,v)],.cons (.nil _),by simp,by simpa using h,?_⟩
    simp only [total,Rat.add_zero]; exact Rat.le_refl
  let x := gate I p z t u v
  have mid : close p z t x := gate_close nn
  obtain ⟨l,r⟩ := two_steps mid u v
  refine ⟨[(u,x),(x,v)],.cons (.cons (.nil _)),by simp,by simp [l,r],?_⟩
  simp only [total,metric,Rat.add_zero,same I nn l,same I nn r]
  change fee I u v x ≤ distance I p z t u v
  rw [distance,if_neg h]
  exact Rat.le_refl

end Orienteering.Discount.Carve.Band.Boundary
