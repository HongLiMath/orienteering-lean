import Orienteering.BitsAffine

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

def crossingBits (b k : Nat) := (b+2*k)+(b+2*k)

/-- Interpolation at two interior points cannot make the next round
depend on the bit lengths of the points themselves. With equal values
the denominator vanishes and the implementation returns zero. -/
theorem Affine.crossing (a : Affine D b k w f) (p : 0 < D) (d : D ≤ 2^b)
    (hx : In w x) (hy : In w y) (ne : x ≠ y) :
    Size (crossingBits b k) (root x y (f x) (f y)) := by
  obtain ⟨m,c,i,j,h⟩ := a
  rw [h _ hx,h _ hy]
  by_cases eq : m = 0
  · have zero : m*x+c - (m*y+c) = 0 := by grind
    rw [root,zero,Rat.div_def,Rat.inv_zero,Rat.mul_zero]
    exact Size.zero _
  have e := root_zero (b := c) ne eq
  have prod : -c / m * m = -c := Rat.div_mul_cancel eq
  have s : root x y (m*x+c) (m*y+c) = -c / m := by
    have : (root x y (m*x+c) (m*y+c) - -c / m) * m = 0 := by grind
    have := (Rat.mul_eq_zero.mp this).resolve_right eq
    grind
  rw [s]
  exact (j.size p d).neg.div (i.size p d)

def Endpoints (b : Nat) (w : Range) := Size b w.low ∧ Size b w.high

theorem Endpoints.mono (h : Endpoints b w) (l : b ≤ k) : Endpoints k w :=
  ⟨h.1.mono l,h.2.mono l⟩

theorem Endpoints.keep (h : Endpoints b w) (e : Size b x) (test : Rat → Bool) :
    Endpoints b (trim test w x) := by
  unfold trim
  split
  · split
    · exact ⟨h.1,e⟩
    · exact ⟨e,h.2⟩
  · exact h

theorem Endpoints.narrow (h : Endpoints b w) {rs : List Rat} (e : ∀ t ∈ rs, Size b t)
    (test : Rat → Bool) : Endpoints b (Param.narrow test w rs) := by
  induction rs generalizing w with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨z,tail⟩ := List.forall_mem_cons.mp e
    exact ih (h.keep z test) tail

theorem Size.half (a : Size b x) : Size (b+1) (x/2) :=
  a.div (Size.nat (m := 2) (by decide))

theorem Endpoints.first (h : Endpoints b w) : Size (b+b+2) (firstPoint w) :=
  (h.1.add h.2).half

theorem Endpoints.second (h : Endpoints b w) : Size (3*b+4) (secondPoint w) :=
  (h.first.add h.2).half.mono (by omega)

end Orienteering.Bits
