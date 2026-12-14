import Orienteering.BinaryPrunedScore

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

def credit (T : Tables V) (n : Nat) (x y : V) (xs : List V) :=
  let t := tally T n (route x y xs)
  (⟨t.out,t.work+4*(n+2)⟩ : Eval _)

def creditCost (n : Nat) := tallyCost n+4*(n+2)

theorem credit_spec (a : Data k T I B) (e : k ≤ n) (sz : xs.length ≤ n+1) (x y : V) :
    Holds (width n) (credit T n x y xs).out (reward I x y xs) ∧
      (credit T n x y xs).work ≤ creditCost n := by
  have l : (route x y xs).length ≤ n+3 := by simp [route];omega
  obtain ⟨r,t⟩ := tally_spec a e l
  exact ⟨r,Nat.add_le_add_right t _⟩

/-- The candidate through the chord must earn the specified reward.
If both candidates do, use their lengths to break the tie. -/
def wins (w : Nat) (gate : Bool) (p p₁ p₂ q₁ q₂ : Fraction) :=
  let ok := atMost (w+1) p p₁
  let other := atMost (w+1) p p₂
  let short := atMost (w+1) q₁ q₂
  (⟨gate && ok.out && (!other.out || short.out),ok.work+other.work+short.work+10⟩ : Eval _)

def winsCost (w : Nat) := 3*(lessCost (w+1)+2)+10

theorem wins_spec (v : Holds w p x) (a : Holds w p₁ r₁) (d : Holds w p₂ r₂)
    (e : Holds w q₁ l₁) (f : Holds w q₂ l₂) (gate : Bool) :
    let y := wins w gate p p₁ p₂ q₁ q₂
    (y.out = true ↔ gate = true ∧ x ≤ r₁ ∧ (x ≤ r₂ → l₁ ≤ l₂)) ∧ y.work ≤ winsCost w := by
  constructor
  · have h := v.le d
    simp only [wins,Bool.and_eq_true,Bool.or_eq_true,v.le a,e.le f]
    grind
  · simp only [wins,atMost,less_work,winsCost]
    omega
end Mixing

end Orienteering.Binary
