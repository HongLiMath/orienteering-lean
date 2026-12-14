import Orienteering.BitsEvents

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

omit [DecidableEq V] in
theorem Prefix.intercepts_size (a : Prefix D b k w P) (d : Data D b I t)
    (lt : w.low < w.high) :
    ∀ r ∈ intercepts I w (P (firstPoint w)) (P (secondPoint w)),
      Size (crossingBits b (k+4)) r := by
  intro r hr
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,y,le⟩ := interior lt
  exact ((a.eval d i).sub (a.eval d j)).crossing d.pos d.den x y (Rat.ne_of_lt le)

theorem Data.prefix_bound (d : Data D b I t) (A : V → Bool) (h : Brackets test w) (n : Nat) :
    Prefix D b (5*n) (search I A t test w n) (execute I A t n) := by
  induction n with
  | zero => exact d.initial A w
  | succ n ih =>
    have ok := (search_spec I A t h n).1
    rw [Nat.mul_succ]
    exact (ih.round d ok).2.2

/-- Upper bound at every intermediate stage. Earlier endpoints can
survive but they are never multiplied into the next new endpoint. -/
def priceBits (b n : Nat) := crossingBits b (5*n + 4)

theorem Data.search_bound (d : Data D b I t) (A : V → Bool) (h : Brackets test w)
    {n : Nat} (init : Endpoints j w) (m : Nat) (le : m ≤ n) :
    Endpoints (j + priceBits b n) (search I A t test w m) := by
  induction m with
  | zero => exact init.mono (Nat.le_add_right ..)
  | succ m ih =>
    have ok := (search_spec I A t h m).1
    have roots := (d.prefix_bound A h m).intercepts_size d ok.lt
    apply (ih (Nat.le_of_succ_le le)).narrow
    intro r hr
    exact (roots r hr).mono (by unfold priceBits crossingBits; omega)

theorem Data.switch_bound (d : Data D b I t) (A : V → Bool) (e : Test V)
    {high : Rat} (pos : 0 ≤ high) (cap : Size j high) :
    Size (j + priceBits b (3*I.vertices.length)) (switch I A t e high) := by
  simp only [switch]
  split
  · exact Size.zero _
  next no =>
    simp at no
    have ok : Brackets (ask I A t e) ⟨0,high⟩ := by
      refine ⟨?_,no.1,no.2⟩
      have dif : (0 : Rat) ≠ high := by intro eq; rw [← eq] at no; grind
      exact Rat.lt_of_le_of_ne pos dif
    have g := d.search_bound A ok (j := j) ⟨Size.zero _,cap⟩
      (3*I.vertices.length) (Nat.le_refl _)
    split
    · exact g.1
    · exact g.2

end Orienteering.Bits
