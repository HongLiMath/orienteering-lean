import Orienteering.BinaryMarkCredit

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

def travel (T : Tables V) (k m : Nat) (H : List (V × V)) :=
  Flow.total ((k+1)*m) (fun e => Geometry.read T k e.1 e.2) H

def travelCost (k m : Nat) := Flow.sumCost ((k+1)*m) m (readCost k)

theorem travel_spec (h : Data k T I B) (l : H.length ≤ m) :
    Value ((k+1)*m) (travelCost k m) (travel T k m H) (DP.total (metric I) H) := by
  have d : Paired Eq H H := by
    clear l
    induction H with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  have u := Flow.sum_spec (read:=fun e : V × V => Geometry.read T k e.1 e.2) (value:=metric I)
    (b:=k) (c:=readCost k) d (fun e e' he => by subst e'; exact ⟨h.dist_holds e.1 e.2,h.dist_work ..⟩) l
  exact ⟨u.1,u.2⟩

def profitWidth (k b n m : Nat) := (2+((2+b+1)*n))+(k+1)*m+1

def profit (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) (H : List (V × V)) :=
  let w := profitWidth k b n m
  Geometry.sub w (Geometry.times w 2 (saved k b n ss H)) (travel T k m H)

def profitCost (k b n m : Nat) :=
  let w := profitWidth k b n m
  Geometry.sumCost w (timesCost w (savedCost k b n m)) (travelCost k m)

theorem profit_spec (h : Data k T I B) (u : Paired (Flow.Matches k b) ss bs)
    (f : bs.length ≤ n) (l : H.length ≤ m) :
    Value (profitWidth k b n m) (profitCost k b n m) (profit T k b n m ss H)
      (Landmark.profit I bs H) := by
  have e : 2+((2+b+1)*n) ≤ profitWidth k b n m := by unfold profitWidth;omega
  have a := (saved_spec u f l).times (Nat.le_refl 2) e
  exact a.sub (travel_spec h l) (Nat.le_refl _)

end Marks

end Orienteering.Binary
