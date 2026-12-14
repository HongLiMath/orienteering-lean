import Orienteering.CarveLayers

namespace Orienteering.Discount.Carve

variable {V : Type} {I : Instance V} {x : V} {D L j : Nat} {h : Rat} {xs : List V}

def inside (I : Instance V) (h : Rat) (x : V) (j : Nat) (y : V) :=
  decide (I.d x y ≤ (j:Rat)*h)

def ball (I : Instance V) (h : Rat) (x : V) (xs : List V) (j : Nat) :=
  xs.filter (inside I h x j)

def outside (I : Instance V) (h : Rat) (x : V) (xs : List V) (j : Nat) :=
  xs.filter fun y => !inside I h x j y

def crowd (I : Instance V) (h : Rat) (x : V) (xs : List V) (D j : Nat) :=
  decide (D*(ball I h x xs (j+1)).length ≤ (D+1)*(ball I h x xs j).length)

def pick (I : Instance V) (h : Rat) (x : V) (xs : List V) (D L : Nat) :=
  ((List.range (layers D L)).find? (crowd I h x xs D)).getD 0

theorem mem_ball {y : V} :
    y ∈ ball I h x xs j ↔ y ∈ xs ∧ I.d x y ≤ (j:Rat)*h := by
  simp [ball,inside]

theorem mem_outside {y : V} :
    y ∈ outside I h x xs j ↔ y ∈ xs ∧ ¬ I.d x y ≤ (j:Rat)*h := by
  simp [outside,inside]

theorem center (m : x ∈ xs) (nn : 0 ≤ h) (I : Instance V) (j : Nat) :
    x ∈ ball I h x xs j := by
  rw [mem_ball,I.diag]
  exact ⟨m,Rat.mul_nonneg Rat.natCast_nonneg nn⟩

theorem pick_spec (I : Instance V) (m : x ∈ xs) (nn : 0 ≤ h)
    (pos : 0 < D) (small : xs.length < L^4) :
    let i := pick I h x xs D L
    i < layers D L ∧ D*(ball I h x xs (i+1)).length ≤ (D+1)*(ball I h x xs i).length := by
  have nonempty := List.length_pos_of_mem (center m nn I 0)
  have short := Nat.lt_of_le_of_lt (List.length_filter_le (inside I h x (layers D L)) xs) small
  obtain ⟨j,lt,le⟩ := thin_layer (f := fun i => (ball I h x xs i).length) pos nonempty short
  unfold pick
  cases eq : (List.range (layers D L)).find? (crowd I h x xs D) with
  | none =>
    exact False.elim (List.find?_eq_none.mp eq j (List.mem_range.mpr lt) (decide_eq_true le))
  | some i =>
    have yes := List.find?_some eq
    unfold crowd at yes
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some eq),of_decide_eq_true yes⟩

def Far (I : Instance V) (h : Rat) (us vs : List V) :=
  ∀ u ∈ us, ∀ v ∈ vs, h < I.d u v

def Narrow (I : Instance V) (r : Rat) (us : List V) :=
  ∀ u ∈ us, ∀ v ∈ us, I.d u v ≤ 2*r

theorem far_ball (I : Instance V) (h : Rat) (x : V) (xs : List V) (j : Nat) :
    Far I h (ball I h x xs j) (outside I h x xs (j+1)) := by
  intro u mu v mv
  have inU := (mem_ball.mp mu).2
  have outV := (mem_outside.mp mv).2
  have tri := I.triangle x u v
  rw [Rat.natCast_add,Rat.add_mul] at outV
  grind

theorem narrow_ball (I : Instance V) (x : V) (xs : List V) (nn : 0 ≤ h)
    (lt : j < layers D L) :
    Narrow I ((layers D L:Rat)*h) (ball I h x xs j) := by
  intro u mu v mv
  have inU := (mem_ball.mp mu).2
  have inV := (mem_ball.mp mv).2
  have tri := I.triangle u x v
  rw [I.symm u x] at tri
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_of_lt lt)) nn
  grind

end Orienteering.Discount.Carve
