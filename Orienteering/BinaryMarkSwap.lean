import Orienteering.BinaryMarkAdd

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

open Evaluation (bulk Fits charged fixedOrder joinRows appendCost)

def swap (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) (xs : List V)
    (ts : List (Trip V)) (ys : List V) (us : List (Trip V)) :=
  let a := addTo T k b n m ss xs (arcs ts) ys us
  let c := addTo T k b n m ss ys (arcs us) xs ts
  let x := arcs ts
  let y := arcs us
  joinRows (joinRows a ⟨[(x++y,y++x)],16*(m+1)⟩) c

def swapCost (k b n m : Nat) :=
  let a := addToCost k b n m
  appendCost (appendCost a (16*(m+1))) a

theorem swap_spec (a : Data k T I B) (d : Paired (Flow.Matches k b) ss (increments fs))
    (c : (increments fs).length ≤ n) (x : xs.length ≤ k) (y : ys.length ≤ k)
    (l : bulk ts+bulk us ≤ m) :
    let r := swap T k b n m ss xs ts ys us
    r.out = Landmark.swap I fs xs ts ys us ∧ Evaluation.Fits r (swapCost k b n m) := by
  unfold bulk at l
  obtain ⟨p,t⟩ := addTo_spec a d c x y
    (show (arcs ts).length+bulk us ≤ m by unfold bulk;omega)
  obtain ⟨q,v⟩ := addTo_spec a d c y x
    (show (arcs us).length+bulk ts ≤ m by unfold bulk;omega)
  constructor
  · simp only [swap,joinRows,p,q,Landmark.swap]
  exact Evaluation.join_le (Evaluation.join_le t ⟨Nat.le_refl _,by
    change 1 ≤ 16*(m+1);omega⟩) v

end Marks

end Orienteering.Binary
