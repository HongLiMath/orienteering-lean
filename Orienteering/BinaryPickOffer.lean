import Orienteering.BinaryCompareOffers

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

def pick (T : Tables V) (n : Nat) (x y : V) (gate : Bool) (p : Fraction) (xs ys : List V) :=
  let a := credit T n x y xs
  let d := credit T n x y ys
  let e := travel T n x y xs
  let f := travel T n x y ys
  let r := wins (width n) gate p a.out d.out e.out f.out
  (⟨if r.out then xs else ys,a.work+d.work+e.work+f.work+r.work+12⟩ : Eval _)

def pickCost (n : Nat) :=
  creditCost n+creditCost n+travelCost n+travelCost n+winsCost (width n)+12

def choice (I : Instance V) (x y : V) (gate : Bool) (v : Rat) (xs ys : List V) :=
  if gate = true ∧ v ≤ reward I x y xs ∧
      (v ≤ reward I x y ys → Orienteering.length I x y xs ≤ Orienteering.length I x y ys)
    then xs else ys

theorem pick_spec (u : Data k T I B) (l : k ≤ n)
    (s : Holds (width n) p x) (a : xs.length ≤ n+1) (d : ys.length ≤ n+1)
    (x₀ y₀ : V) (gate : Bool) :
    let z := pick T n x₀ y₀ gate p xs ys
    z.out = choice I x₀ y₀ gate x xs ys ∧ z.work ≤ pickCost n ∧ z.out.length ≤ n+1 := by
  obtain ⟨b,p₁⟩ := credit_spec u l a x₀ y₀
  obtain ⟨c,p₂⟩ := credit_spec u l d x₀ y₀
  obtain ⟨e,q₁⟩ := travel_spec u l a x₀ y₀
  obtain ⟨f,q₂⟩ := travel_spec u l d x₀ y₀
  obtain ⟨eq,r⟩ := wins_spec s b c e f gate
  refine ⟨?_,Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p₁ p₂) q₁) q₂) r) _,?_⟩
  · simp only [pick,choice,eq]
  · simp only [pick]
    split <;> assumption
end Mixing

end Orienteering.Binary
