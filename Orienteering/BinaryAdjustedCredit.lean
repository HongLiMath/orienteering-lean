import Orienteering.BinaryPickOffer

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
variable {tree nextTree : Wood V} {rules levels : List (V → Bool)}
    {xs ys : List V} {x₀ y₀ : V}
variable {zs : List V} {a₀ : V} {p₁ p₂ q₁ q₂ : Fraction}
    {r₁ r₂ l₁ l₂ : Rat}

def pay (w : Nat) (p q : Fraction) :=
  let e := atMost (w+1) p q
  let z := unpack w (if e.out then p else q)
  (⟨z.out,e.work+z.work+6⟩ : Eval _)

def payCost (w : Nat) := lessCost (w+1)+2+unpackCost w+6

theorem pay_spec (a : Holds w p x) (d : Holds w q L) :
    (pay w p q).out = (if x ≤ L then x else L) ∧ (pay w p q).work ≤ payCost w := by
  simp only [pay,a.le d]
  constructor
  · split
    · exact unpack_eq a
    · exact unpack_eq d
  · simp only [atMost,less_work,payCost]
    exact Nat.add_le_add_right (Nat.add_le_add_left (unpack_work ..) _) _

def adjusted (T : Tables V) (n : Nat) (a x y : V) (p : Fraction) :=
  let r := lookup n (a,x) T.dist
  let s := lookup n (a,y) T.dist
  let w := width n+n+1
  let t := radd (w+1) p r.out
  let d := rsub (w+n+1+1) t.out s.out
  let z := unpack (w+n+1) d.out
  (⟨z.out,r.work+s.work+t.work+d.work+z.work+12⟩ : Eval _)

def adjustedCost (n : Nat) :=
  let w := width n+n+1
  readCost n+readCost n+addCost (w+1)+(addCost (w+n+1+1)+2)+unpackCost (w+n+1)+12

theorem adjusted_spec (u : Data n T I B) (v : Holds (width n) p x) (s a b : V) :
    (adjusted T n s a b p).out = x+I.d s a-I.d s b ∧
    (adjusted T n s a b p).work ≤ adjustedCost n := by
  have t := v.add (u.dist_holds s a) (Nat.le_refl _)
  have d := t.sub (u.dist_holds s b) (Nat.le_refl _)
  simp only [adjusted,adjustedCost]
  exact ⟨unpack_eq d,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (u.dist_work s a) (u.dist_work s b))
    (radd_work ..)) (rsub_work ..)) (unpack_work ..)) _⟩
end Mixing

end Orienteering.Binary
