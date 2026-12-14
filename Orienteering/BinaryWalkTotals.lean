import Orienteering.BinaryInstanceView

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

theorem lookup_same {X : Type} [DecidableEq X] (k n : Nat) (x : X) (ys : List (X × Fraction)) :
    (lookup k x ys).out = (lookup n x ys).out := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    cases a
    simp only [lookup]
    split
    · rfl
    · exact ih

theorem widen (a : Data k T I B) (e : k ≤ n) : Data n T I B := by
  refine ⟨Nat.le_trans a.size e,a.raw.mono e,a.budget.mono e,a.vertices,
    Nat.le_trans a.dist_len (Nat.mul_le_mul e e),Nat.le_trans a.prize_len e,?_,?_,a.money⟩
  · intro x y
    rw [lookup_same n k]
    exact a.dist x y
  · intro x
    rw [lookup_same n k]
    exact a.prize x

variable {xs : List V}

def tally (T : Tables V) (n : Nat) (xs : List V) := Binary.collect T n xs T.vertices
def tallyCost (n : Nat) := n*collectStep n+1

theorem tally_spec (a : Data k T I B) (e : k ≤ n) (sz : xs.length ≤ n+3) :
    Holds (width n) (tally T n xs).out (value I xs) ∧ (tally T n xs).work ≤ tallyCost n := by
  have h := widen a e
  simp only [tally,tallyCost,h.vertices,value]
  exact ⟨⟨h.collect_correct xs h.size,h.prize_size xs h.size⟩,
    Nat.le_trans (h.collect_work sz _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.size) 1)⟩

def travelCost (n : Nat) := (n+1)*travelStep n+readCost n

theorem travel_spec (a : Data k T I B) (e : k ≤ n) (sz : xs.length ≤ n+1) (x y : V) :
    Holds (width n) (travel T n x y xs).out (Orienteering.length I x y xs) ∧
      (travel T n x y xs).work ≤ travelCost n := by
  have h := widen a e
  exact ⟨⟨h.travel_correct x y sz,h.travel_size x y sz⟩,Nat.le_trans (h.travel_work ..)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ sz) _)⟩
end Mixing

end Orienteering.Binary
