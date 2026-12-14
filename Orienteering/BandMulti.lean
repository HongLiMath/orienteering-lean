import Orienteering.BandEnds

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {zs : List V} {A : V × V → Bool}

def between (p : V → Rat) (u x v : V) :=
  (p u ≤ p x ∧ p x ≤ p v) ∨ (p v ≤ p x ∧ p x ≤ p u)

def Closed (p : V → Rat) (A : V × V → Bool) :=
  ∀ u x v, between p u x v → A (u,v) → A (u,x) ∧ A (x,v)

theorem allowed_closed (p : V → Rat) (z : V) (t : Rat) :
    Closed p (allowed p z t) := by
  intro u x v mid ok
  simp only [allowed,decide_eq_true_eq] at *
  unfold between at mid
  grind

theorem closed_both {B : V × V → Bool} (a : Closed p A) (b : Closed p B) :
    Closed p (fun e => A e && B e) := by
  intro u x v mid ok
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨l₁,l₂⟩ := a _ _ _ mid l
  obtain ⟨r₁,r₂⟩ := b _ _ _ mid r
  simp [l₁,l₂,r₁,r₂]

theorem inside_gate (nn : 0 ≤ t) (block : ¬allowed p z t (u,v)) :
    between p u (gate I p z t u v) v := by
  have c : close p z t (gate I p z t u v) := gate_close nn
  simp only [close,allowed,decide_eq_true_eq] at c block
  unfold between
  grind

def legal (p : V → Rat) (zs : List V) (t : Rat) (e : V × V) :=
  zs.all (fun z => allowed p z t e)

theorem legal_iff : legal p zs t e ↔ ∀ z ∈ zs, allowed p z t e := by
  simp [legal]

def impose (I : Instance V) (p : V → Rat) (t : Rat) (nn : 0 ≤ t) :
    List V → Instance V
  | [] => I
  | z::zs => metricAt (impose I p t nn zs) p z t nn

theorem unchanged (I : Instance V) (nn : 0 ≤ t) (h : legal p zs t (u,v)) :
    (impose I p t nn zs).d u v = I.d u v := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨le,rest⟩ := List.forall_mem_cons.mp (legal_iff.mp h)
    rw [impose,same _ nn le,ih (legal_iff.mpr rest)]

theorem longer (I : Instance V) (p : V → Rat) (nn : 0 ≤ t) (zs : List V) (u v : V) :
    I.d u v ≤ (impose I p t nn zs).d u v := by
  induction zs with
  | nil => exact Rat.le_refl
  | cons z zs ih => exact Rat.le_trans ih (lower _ p z t u v)

theorem short_edge (p : V → Rat) (zs : List V) (t : Rat)
    (l : p u - p v ≤ 10*t) (r : p v - p u ≤ 10*t) : legal p zs t (u,v) := by
  apply legal_iff.mpr
  intro z _
  simp [allowed]
  grind

end Orienteering.Discount.Carve.Band.Boundary
