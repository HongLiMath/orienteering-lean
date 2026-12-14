import Orienteering.BinaryMarkProfit

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}

theorem choose_paired {X Y : Type} {xs : List X} {ys : List Y} {P : X → Y → Prop}
    {test : X → Eval Bool} {check : Y → Bool} (h : Paired P xs ys) (l : ys.length ≤ n)
    (s : ∀ x y, P x y → (test x).out = check y ∧ (test x).work ≤ c) :
    Paired P (Geometry.choose test xs).out (ys.filter check) ∧
      (Geometry.choose test xs).work ≤ Geometry.chooseCost n c := by
  induction h generalizing n with
  | nil => exact ⟨.nil,by simp [Geometry.choose,Geometry.chooseCost]⟩
  | cons a _ ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨p,t⟩ := ih (Nat.le_of_succ_le_succ l)
      obtain ⟨b,e⟩ := s _ _ a
      simp only [Geometry.choose,List.filter_cons,b,Geometry.chooseCost,Nat.succ_mul n]
      unfold Geometry.chooseCost at t
      refine ⟨?_,by omega⟩
      split
      · exact .cons a p
      exact p

def skip (k : Nat) (H : List (V × V)) (z : Charge V) :=
  let y := Geometry.someTrue (incident k z) H
  (⟨!y.out,y.work+2⟩ : Eval _)

def exclude (k : Nat) (ss : List (Charge V)) (H : List (V × V)) :=
  Geometry.choose (skip k H) ss

def excludeCost (k n m : Nat) :=
  Geometry.chooseCost n (Geometry.chooseCost m (incidentCost k)+2)

theorem exclude_spec (h : Paired (Flow.Matches k b) ss bs) (f : bs.length ≤ n)
    (l : H.length ≤ m) :
    Paired (Flow.Matches k b) (exclude k ss H).out (Landmark.available bs H) ∧
    (exclude k ss H).work ≤ excludeCost k n m := by
  unfold exclude Landmark.available excludeCost
  apply choose_paired h f
  intro x y d
  obtain ⟨a,e⟩ := (incident_spec d).someTrue l
  simp only [skip,Discount.touches,a]
  exact ⟨trivial,Nat.add_le_add_right e _⟩

end Marks

end Orienteering.Binary
