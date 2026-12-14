import Orienteering.BandBill

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

def close (p : V → Rat) (z : V) (t : Rat) (v : V) :=
  decide (p z - 5*t ≤ p v ∧ p v ≤ p z + 5*t)

def allowed (p : V → Rat) (z : V) (t : Rat) (e : V × V) :=
  decide ((p e.1 ≤ p z + 5*t ∧ p e.2 ≤ p z + 5*t) ∨
    (p z - 5*t ≤ p e.1 ∧ p z - 5*t ≤ p e.2))

theorem swap (p : V → Rat) (z : V) (t : Rat) (u v : V) :
    allowed p z t (u,v) = allowed p z t (v,u) := by
  simp [allowed,and_comm]

theorem two_steps (h : close p z t x) (u v : V) :
    allowed p z t (u,x) ∧ allowed p z t (x,v) := by
  simp [close,allowed] at *
  grind

theorem middle (h : ¬ allowed p z t (u,v))
    (l : allowed p z t (u,x)) (r : allowed p z t (x,v)) : close p z t x := by
  simp [close,allowed] at *
  grind

def fee (I : Instance V) (u v q : V) := I.d u q + I.d q v

def best (I : Instance V) (z u v : V) : List V → V
  | [] => z
  | q::qs =>
    let y := best I z u v qs
    if fee I u v q ≤ fee I u v y then q else y

theorem best_spec (I : Instance V) (z u v : V) (qs : List V) :
    let y := best I z u v qs
    (y = z ∨ y ∈ qs) ∧ ∀ q ∈ qs, fee I u v y ≤ fee I u v q := by
  induction qs with
  | nil => simp [best]
  | cons q qs ih =>
    simp only [best,List.mem_cons] at *
    split <;> grind

def gate (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (u v : V) :=
  best I z u v (I.vertices.filter (close p z t))

theorem gate_close (nn : 0 ≤ t) : close p z t (gate I p z t u v) := by
  rcases (best_spec I z u v (I.vertices.filter (close p z t))).1 with h|h
  · unfold gate; rw [h]
    simp [close]
    grind
  exact (List.mem_filter.mp h).2

def distance (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (u v : V) :=
  if allowed p z t (u,v) then I.d u v else fee I u v (gate I p z t u v)

theorem lower (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (u v : V) :
    I.d u v ≤ distance I p z t u v := by
  unfold distance
  split
  · exact Rat.le_refl
  exact I.triangle ..

theorem via_gate (I : Instance V) (h : close p z t x) (u v : V) :
    distance I p z t u v ≤ fee I u v x := by
  unfold distance
  split
  · exact I.triangle ..
  exact (best_spec I z u v (I.vertices.filter (close p z t))).2 x
    (List.mem_filter.mpr ⟨I.complete _,h⟩)

end Orienteering.Discount.Carve.Band.Boundary
