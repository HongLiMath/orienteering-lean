import Orienteering.BinaryReadNumeral

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}

theorem coprime (n : Nat) (p : Fraction) (nz : numeral n p.den ≠ 0)
    (h : numeral n (divisor n p).out = 1) :
    (signed p.num.neg (numeral n p.num.mag)).natAbs.Coprime (numeral n p.den) := by
  have e : (signed p.num.neg (numeral n p.num.mag)).natAbs = numeral n p.num.mag := by
    cases p.num.neg <;> simp [signed]
  rw [e]
  exact (divisor_eq n p nz).symm.trans h

def copyCost (n : Nat) := 32*(n+1)*(n+1)

def unpack (b : Nat) (p : Fraction) : Eval Rat :=
  let n := b+1
  let d := divisor n p
  let x := if nz : numeral n p.den ≠ 0 then
      if h : numeral n d.out = 1 then
        Rat.mk' (signed p.num.neg (numeral n p.num.mag)) (numeral n p.den)
          nz (coprime n p nz h)
      else 0
    else 0
  ⟨x,d.work+copyCost n⟩

def unpackCost (b : Nat) := (2*(b+1)+1)*gcdStep (b+1)+1+copyCost (b+1)

theorem unpack_work (b : Nat) (p : Fraction) : (unpack b p).work ≤ unpackCost b :=
  Nat.add_le_add_right (euclid_work (b+1) (2*(b+1)+1) _ _) _

theorem unpack_eq (h : Holds b p x) : (unpack b p).out = x := by
  have e : signed p.num.neg (numeral (b+1) p.num.mag) = x.num := by
    rw [numeral_eq h.fits.1]
    exact h.rep.num
  have a : numeral (b+1) p.den = x.den := (numeral_eq h.fits.2).trans h.rep.den
  have nz : numeral (b+1) p.den ≠ 0 := by rw [a]; exact x.den_nz
  have eq : numeral (b+1) (divisor (b+1) p).out = 1 := by
    rw [divisor_eq _ _ nz,numeral_eq h.fits.1,← abs_int,h.rep.num,a]
    exact x.reduced
  simp only [unpack,dif_pos nz,dif_pos eq]
  exact Rat.ext e a
end Mixing

end Orienteering.Binary
