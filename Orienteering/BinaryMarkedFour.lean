import Orienteering.BinaryMarkedReference

namespace Orienteering.Binary

namespace Marked
open Bits Growth Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Growth.Completion.Virtual
open Growth.Meter (Result)
open Evaluation (charged joinRows)
open Mixing (Sim PairReady)
open Flow (Charge)
open Forest (Journal)

variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {u v orig : V} {left right : List (Charge V)} {f f' : Landmark.Proposal V}
    {d : Landmarks.Task V} {plan : Completion.Plan V} {cfg : Landmarks.Config}
    {g : Landmarks.Guess V} {π : Fraction × Fraction} {θ : Rat × Rat}
    {α β : Journal V} {r s : Growth.Record V}

def four (T : Tables V) (k c l h n j m b : Nat) (I : Instance V)
    (plan : Completion.Plan V) (α β : Journal V) (r s : Growth.Record V)
    (left right : List (Charge V)) (p a q : Fraction)
    (xs ys : List (Landmark.Proposal V)) :=
  let u := ends T k c l h n j I plan r left p xs
  let v := ends T k c l h n j I plan s right p ys
  let z := offer T k c l h n j I plan r left right p a xs ys
  let g := returns T k c l h n j m b I plan α β r s right p q ys
  joinRows (joinRows u v) (joinRows z g)

def factor (k c l h n j m b : Nat) :=
  Mixing.factor k n c m b j + pathCost k c l h + stepCost k c l h

theorem four_sim (z : Data k T I B) (e : Side k c h I d x left) (v : Side k c h I d y right)
    (s : Holds l p d.goal) (t : Holds l a d.diam)
    (u : PairReady T I k n j (Mixing.factor k n c m b j) c m b α β
      (Meter.evaluate I d.activeSet x).out (Meter.evaluate I d.activeSet y).out q η)
    (r : d.plan.n ≤ n) (g : 4*h ≤ n) :
    Sim n (factor k c l h n j m b)
      (four T k c l h n j m b I d.plan α β (Meter.evaluate I d.activeSet x).out
        (Meter.evaluate I d.activeSet y).out left right p a q (d.entries I x) (d.entries I y))
      (reference I d x y η h j m) := by
  have b₀ : Mixing.factor k n c m b j ≤ factor k c l h n j m b := by unfold factor;omega
  have b₁ : pathCost k c l h ≤ factor k c l h n j m b := by unfold factor;omega
  have b₂ : stepCost k c l h ≤ factor k c l h n j m b := Nat.le_add_left ..
  have leftEnd := ends_sim z e s u.toReady r b₀ b₁
  have rightEnd := ends_sim z v s u.toReady r b₀ b₁
  have move := offer_sim z e v s t b₂ u.toReady r b₀ (Meter.evaluate I d.activeSet x).out
  have last := returns_sim z v s u r g b₀ b₁
  exact (leftEnd.join rightEnd).join (move.join last)

end Marked

end Orienteering.Binary
