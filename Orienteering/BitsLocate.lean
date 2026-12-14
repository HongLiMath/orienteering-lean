import Orienteering.BitsProducts

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {s : State V} {o : Offer V} {p : Cursor V}

open Growth.Param.PriceGrid
variable {e : Test V}

def probing (b j n : Nat) :=
  10*(b+(3*(j+priceBits b n)+4)+2*(5*n+3))+6

/-- At a call to stepAt, both runs and every pair of tests use the
current endpoints. This statement includes roots outside the range. -/
theorem Data.locate (a : Data D b I t) (A : V → Bool) (e : Test V)
    (ok : Brackets (ask I A t e) w) (h : Endpoints j w) {m n : Nat} (le : m ≤ n) :
    let v := (PriceGrid.locate I A t e w m).out
    let p := (runTo I A t m (firstPoint v)).out
    let q := (runTo I A t m (secondPoint v)).out
    Endpoints (j+priceBits b n) v ∧
    (∀ i r, ∀ z ∈ roundTerms I A t v m i r, Size (probing b j n) z) ∧
    (∀ z ∈ intercepts I v p q, Size (priceBits b n) z) := by
  have bound := a.search_bound A ok h m le
  have pre := a.prefix_bound A ok m
  have lt := (search_spec I A t ok m).1.lt
  simp only [locate_eq,runTo_eq]
  refine ⟨bound,?_,?_⟩
  · intro i r z mem
    exact (a.intermediates_size A bound m i r z mem).mono (by unfold probing; omega)
  · intro z mem
    exact (pre.intercepts_size a lt z mem).mono (by unfold priceBits crossingBits; omega)

theorem Data.change_at (a : Data D b I t) (A : V → Bool) (e : Test V)
    {high : Rat} (pos : 0 ≤ high) (cap : Size j high) :
    Size (j + priceBits b (3*I.vertices.length)) (changeAt I A t e high).out := by
  rw [changeAt_eq]
  exact a.switch_bound A e pos cap

theorem Raw.change_at (a : Raw b I) (time : Size b t) (A : V → Bool) (e : Test V)
    {high : Rat} (pos : 0 ≤ high) (cap : Size j high) :
    Size (j + priceBits (inputBits I.vertices.length b) (3*I.vertices.length))
      (changeAt I A t e high).out := by
  obtain ⟨_,d⟩ := a.data time
  exact d.change_at A e pos cap

end Orienteering.Bits
