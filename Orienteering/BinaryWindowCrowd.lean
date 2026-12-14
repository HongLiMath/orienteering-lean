import Orienteering.BinaryWindowBall

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type}
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

def crowd (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction)
    (x : V) (xs : List V) (D i : Nat) :=
  let y := ball A w a x xs (i+1)
  let z := ball A w a x xs i
  let charge := 16*(D+1)*(xs.length+1)
  (⟨decide (D*y.out.length ≤ (D+1)*z.out.length),y.work+z.work+charge⟩ : Eval _)

def crowdCost (w c j m h : Nat) :=
  ballCost w c j m+ballCost w c j m+16*(h+1)*(m+1)

theorem crowd_spec (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : i+1+b ≤ w) (z : xs.length ≤ m) (x : V) (D : Nat) :
    (crowd A w a x xs D i).out = Carve.crowd I g x xs D i ∧
      (crowd A w a x xs D i).work ≤ crowdCost w c j m D := by
  obtain ⟨a₁,t₁⟩ := ball_spec d v l t z x
  obtain ⟨a₂,t₂⟩ := ball_spec d v l (show i+b ≤ w by omega) z x
  simp only [crowd,Carve.crowd,a₁,a₂]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add t₁ t₂) (Nat.mul_le_mul_left _ (Nat.succ_le_succ z))⟩

def search (test : Nat → Eval Bool) : List Nat → Eval (Option Nat)
  | [] => ⟨none,1⟩
  | i :: us =>
    let v := test i
    let t := search test us
    ⟨if v.out then some i else t.out,v.work+t.work+6⟩

theorem search_spec {test : Nat → Eval Bool} {r : Nat → Bool} {us : List Nat}
    (d : ∀ i ∈ us, (test i).out = r i ∧ (test i).work ≤ c) :
    (search test us).out = us.find? r ∧ (search test us).work ≤ Geometry.chooseCost us.length c := by
  induction us with
  | nil => exact ⟨rfl,by simp [search,Geometry.chooseCost]⟩
  | cons i us ih =>
    obtain ⟨⟨e,h⟩,t⟩ := List.forall_mem_cons.mp d
    obtain ⟨eq,w₀⟩ := ih t
    simp only [search,e,eq,List.find?_cons,List.length_cons,Geometry.chooseCost,Nat.succ_mul us.length]
    unfold Geometry.chooseCost at w₀
    exact ⟨by cases r i <;> rfl,by omega⟩

end Windows

end Orienteering.Binary
