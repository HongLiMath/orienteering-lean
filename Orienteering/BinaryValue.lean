import Orienteering.BinaryFinish

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}


structure Holds (k : Nat) (p : Fraction) (x : Rat) : Prop where
  rep : Represents p x
  size : Size k x

theorem Holds.mono (h : Holds b p a) (l : b ≤ k) : Holds k p a := ⟨h.rep,h.size.mono l⟩

theorem Holds.fits (h : Holds k p a) : Within (k+1) p := h.rep.fits h.size

theorem Holds.of_input (h : Size k a) : Holds k (input k a) a :=
  ⟨input_correct h,h⟩

theorem Holds.zero (k : Nat) : Holds k Binary.zero 0 := ⟨zero_rep,Size.zero k⟩

theorem Holds.add (f : Holds b p x) (g : Holds c q y) (l : b+c+1 ≤ k) :
    Holds (b+c+1) (radd (k+1) p q).out (x+y) :=
  ⟨radd_correct (f.mono (by omega : b ≤ k)).fits (g.mono (by omega : c ≤ k)).fits f.rep g.rep,
    f.size.add g.size⟩

theorem Holds.sub (f : Holds b p x) (g : Holds c q y) (l : b+c+1 ≤ k) :
    Holds (b+c+1) (rsub (k+1) p q).out (x-y) :=
  ⟨rsub_correct (f.mono (by omega : b ≤ k)).fits (g.mono (by omega : c ≤ k)).fits f.rep g.rep,
    f.size.sub g.size⟩

theorem Holds.mul (f : Holds b p x) (g : Holds c q y) (l : b+c ≤ k) :
    Holds (b+c) (rmul (k+1) p q).out (x*y) :=
  ⟨rmul_correct (f.mono (by omega : b ≤ k)).fits (g.mono (by omega : c ≤ k)).fits f.rep g.rep,
    f.size.mul g.size⟩

theorem Holds.div (f : Holds b p x) (g : Holds c q y) (l : b+c ≤ k) :
    Holds (b+c) (rdiv (k+1) p q).out (x/y) :=
  ⟨rdiv_correct (f.mono (by omega : b ≤ k)).fits (g.mono (by omega : c ≤ k)).fits f.rep g.rep,
    f.size.div g.size⟩

theorem Holds.le (f : Holds k p x) (g : Holds k q y) :
    (atMost (k+1) p q).out = true ↔ x ≤ y := atMost_iff f.fits g.fits f.rep g.rep

theorem Holds.lt (f : Holds k p x) (g : Holds k q y) :
    (less (k+1) p q).out = true ↔ x < y := less_iff f.fits g.fits f.rep g.rep

theorem Holds.eq (f : Holds k p x) (g : Holds k q y) :
    (equal (k+1) p q).out = true ↔ x = y := equal_iff f.fits g.fits f.rep g.rep

end Orienteering.Binary
