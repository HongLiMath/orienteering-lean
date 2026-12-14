import Orienteering.BinaryAdjustedCredit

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

def record (T : Tables V) (n : Nat) (plan : Completion.Plan V) (p : Fraction) (xs : List V) :=
  let a := credit T n plan.x plan.y xs
  let d := travel T n plan.x plan.y xs
  let g := pay (width n) p a.out
  let z := adjusted T n plan.a plan.x plan.y d.out
  (⟨DP.Arc.mk plan.i plan.j (plan.x::xs) g.out z.out 0,
    a.work+d.work+g.work+z.work+12⟩ : Eval _)

def recordCost (n : Nat) := creditCost n+travelCost n+payCost (width n)+adjustedCost n+12

def entry (I : Instance V) (plan : Completion.Plan V) (v : Rat) (xs : List V) :=
  let got := reward I plan.x plan.y xs
  DP.Arc.mk plan.i plan.j (plan.x::xs) (if v ≤ got then v else got)
    (Orienteering.length I plan.x plan.y xs + I.d plan.a plan.x - I.d plan.a plan.y) 0

theorem record_spec (u : Data k T I B) (l : k ≤ n) (s : Holds (width n) p x)
    (a : xs.length ≤ n+1) (plan : Completion.Plan V) :
    let z := record T n plan p xs
    z.out = entry I plan x xs ∧ z.work ≤ recordCost n := by
  obtain ⟨b,t⟩ := credit_spec u l a plan.x plan.y
  obtain ⟨c,w⟩ := travel_spec u l a plan.x plan.y
  obtain ⟨e,y⟩ := pay_spec s b
  obtain ⟨f,g⟩ := adjusted_spec (widen u l) c plan.a plan.x plan.y
  refine ⟨?_,Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t w) y) g) _⟩
  simp only [record,entry,e,f]

def offer (T : Tables V) (n : Nat) (plan : Completion.Plan V) (xs ys zs : List V) :=
  let v := tally T n xs
  let t := pick T n plan.x plan.y (decide (0 < plan.gaps.length)) v.out ys zs
  let d := record T n plan v.out t.out
  (⟨d.out,v.work+t.work+d.work+4*(plan.gaps.length+1)+8⟩ : Eval _)

def offerCost (n : Nat) := tallyCost n+pickCost n+recordCost n+4*(n+1)+8

theorem offer_spec (u : Data k T I B) (l : k ≤ n) (num : plan.gaps.length ≤ n)
    (a : xs.length ≤ n) (d : ys.length ≤ n+1) (e : zs.length ≤ n+1) :
    let y := offer T n plan xs ys zs
    let v := value I xs
    let path := choice I plan.x plan.y (decide (0 < plan.gaps.length)) v ys zs
    y.out = entry I plan v path ∧ y.work ≤ offerCost n := by
  obtain ⟨x,t⟩ := tally_spec (xs:=xs) u l (by omega)
  obtain ⟨h,q,m⟩ := pick_spec u l x d e plan.x plan.y (decide (0 < plan.gaps.length))
  obtain ⟨r,w⟩ := record_spec u l x m plan
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t q) w)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ num))) _⟩
  simp only [offer]
  rw [r,h]
end Mixing

end Orienteering.Binary
