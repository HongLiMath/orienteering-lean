import Orienteering.BinarySumTerms

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}

def fare (c l n i : Nat) (p : Fraction) :=
  let d := rmul (1+c+1) (input 1 2) p
  let r := rmul (l*n+(1+c)+1) (input (l*n) ((i*n : Nat):Rat)) d.out
  (⟨r.out,d.work+r.work+2*unaryCost (l*n+l+n+1)+8⟩ : Eval _)

def fareCost (c l n : Nat) :=
  mulCost (1+c+1)+mulCost (l*n+(1+c)+1)+2*unaryCost (l*n+l+n+1)+8

theorem fare_spec (a : Holds c p L) (h : i ≤ l) (n : Nat) :
    Holds (l*n+(1+c)) (fare c l n i p).out (((i*n : Nat):Rat)*(2*L)) ∧
    (fare c l n i p).work ≤ fareCost c l n := by
  have d := (Holds.of_input Size.two).mul a (Nat.le_refl _)
  have u := Holds.of_input (Size.index (Nat.mul_le_mul_right n h))
  simp only [fare,fareCost]
  exact ⟨u.mul d (Nat.le_refl _),Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (rmul_work ..) (rmul_work ..)) _) _⟩

def extra (u j : Nat) (p : Fraction) :=
  let a := rdiv (u+j+1) p (input j (j:Rat))
  (⟨a.out,a.work+unaryCost j+6⟩ : Eval _)

def extraCost (u j : Nat) := cost (u+j+1)+unaryCost j+6

theorem extra_spec (a : Holds w p x) (j : Nat) :
    Holds (w+j) (extra w j p).out (x/(j:Rat)) ∧ (extra w j p).work ≤ extraCost w j := by
  have d := Holds.of_input (Size.index (Nat.le_refl j))
  simp only [extra,extraCost]
  exact ⟨a.div d (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add_right (Op.work .div (w+j+1) p (input j j)) _) _⟩

def combine (b c : Nat) (p q : Fraction) :=
  let d := radd (b+c+1+1) p q
  let r := radd (b+c+1+0+1+1) d.out (input 0 1)
  (⟨r.out,d.work+r.work+8⟩ : Eval _)

def combineCost (b c : Nat) := addCost (b+c+1+1)+addCost (b+c+1+0+1+1)+8

theorem combine_spec (a : Holds b p x) (d : Holds c q y) :
    Holds (b+c+1+1) (combine b c p q).out (x+y+1) ∧
    (combine b c p q).work ≤ combineCost b c := by
  simp only [combine,combineCost]
  exact ⟨(a.add d (Nat.le_refl _)).add (Holds.of_input (Size.one 0)) (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add (radd_work ..) (radd_work ..)) _⟩

end Flow

end Orienteering.Binary
