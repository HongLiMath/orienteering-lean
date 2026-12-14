import Orienteering.BinaryMarkChop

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
variable {ts us vs : List (Trip V)} {log : List (Landmark.Entry V)}
    {fs : List (Frame V)} {f : Landmark.Proposal V} {ans : Landmark.Result V}

open Evaluation (bulk)

structure Cut (V : Type) where
  pieces : Landmark.Result V
  long : Bool
  gain : Bool
  valid : Bool

def assessWidth (k b n m j : Nat) :=
  j+5000+profitWidth k b n m+(k+1)*m

def assess (T : Tables V) (k b n m j : Nat) (ss : List (Charge V)) (p : Fraction)
    (ts : List (Trip V)) :=
  let w := assessWidth k b n m j
  let r := chop T k m (j+m*((k+1)*m+1)) p ts
  let l := Geometry.le w ⟨p,0⟩ (travel T k m (arcs ts))
  let a := profit T k b n m ss (arcs r.out.1)
  let c := profit T k b n m ss (arcs ts)
  let e := Geometry.le w ⟨p,0⟩ (Geometry.times w 5000 a)
  let d := Geometry.le w ⟨zero,0⟩ c
  (⟨Cut.mk r.out l.out e.out d.out,r.work+l.work+e.work+d.work+32*(m+1)⟩ : Eval _)

def assessCost (k b n m j : Nat) :=
  let w := assessWidth k b n m j
  let c := profitCost k b n m
  (m*tripCost k m (j+m*((k+1)*m+1))+1)+cmpCost w 0 (travelCost k m)+
    cmpCost w 0 (timesCost w c)+cmpCost w 0 c+32*(m+1)

def cutAt (I : Instance V) (bs : List (Discount.Block V)) (L : Rat) (ts : List (Trip V)) :=
  let r := Landmark.chop I L ts
  Cut.mk r (decide (L ≤ DP.total (metric I) (arcs ts)))
    (decide (L ≤ 5000*Landmark.profit I bs (arcs r.1)))
    (decide (0 ≤ Landmark.profit I bs (arcs ts)))

theorem assess_spec (h : Data k T I B) (s : Holds j p L) (d : Paired (Flow.Matches k b) ss bs)
    (n₀ : bs.length ≤ n) (l : bulk ts+3 ≤ m) :
    let z := assess T k b n m j ss p ts
    z.out = cutAt I bs L ts ∧ z.work ≤ assessCost k b n m j := by
  unfold bulk at l
  have t : ts.length ≤ m := by omega
  have u : (arcs ts).length ≤ m := by omega
  obtain ⟨e,r⟩ := chop_spec h s u (Nat.add_le_add (Nat.le_refl j) (Nat.mul_le_mul_right ((k+1)*m+1) t))
  have c := Nat.le_trans r (Nat.add_le_add_right (Nat.mul_le_mul_right _ t) 1)
  have o := Landmark.chop_count I L ts
  have g : (arcs (Landmark.chop I L ts).1).length ≤ m := by omega
  let w := assessWidth k b n m j
  have i : j ≤ w := by unfold w assessWidth;omega
  have f : 5000+profitWidth k b n m ≤ w := by unfold w assessWidth;omega
  have a := (Lanes.base s).le (travel_spec h u) i (Nat.le_add_left ..)
  have y := (profit_spec h d n₀ g).times (Nat.le_refl 5000) f
  have x := (Lanes.base s).le y i f
  have z := (Lanes.base (Holds.zero 0)).le (profit_spec h d n₀ u)
    (Nat.zero_le w) (by omega)
  simp only [assess,cutAt,e,show assessWidth k b n m j = w from rfl,a.eq,x.eq,z.eq]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c a.work)
    x.work) z.work) _⟩

end Marks

end Orienteering.Binary
