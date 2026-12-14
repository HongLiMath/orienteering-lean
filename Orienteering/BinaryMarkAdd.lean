import Orienteering.BinaryMarkArrange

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

def addTo (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) (xs : List V)
    (H : List (V × V)) (ys : List V) (ts : List (Trip V)) :=
  let a := unpaid k ss xs H ys
  let r := arrange T k b n m a.out [] ts
  charged (a.work+r.work+16*(m+1)) (fixedOrder H ts r.out)

def chainCost (m : Nat) := Evaluation.fixedRate m m

def addToCost (k b n m : Nat) :=
  unpaidCost k n m+(m*orderCost k b n m+1)+16*(m+1)+chainCost m+4

theorem addTo_spec (a : Data k T I B) (d : Paired (Flow.Matches k b) ss (increments fs))
    (c : (increments fs).length ≤ n) (x : xs.length ≤ k) (y : ys.length ≤ k)
    (l : H.length+bulk ts ≤ m) :
    let r := addTo T k b n m ss xs H ys ts
    r.out = Landmark.addTo I fs xs H ys ts ∧ Evaluation.Fits r (addToCost k b n m) := by
  obtain ⟨u,w,f⟩ := unpaid_spec d c x y (show H.length ≤ m by omega)
  obtain ⟨e,t⟩ := arrange_spec a u f (show ([] : List (V × V)).length+bulk ts ≤ m by
    rw [List.length_nil]; omega)
  have p := Evaluation.sort_spec I (Landmark.unpaid fs xs H ys) m [] ts
  unfold bulk at l
  have g : ts.length ≤ m := by omega
  have q := Evaluation.fixed_le (es:=H) (show H.length+(arcs ts).length ≤ m by omega)
    g p.2.1
  rw [p.1] at q
  have j := Nat.le_trans t (Nat.add_le_add_right (Nat.mul_le_mul_right _ g) 1)
  dsimp only [addTo]
  rw [e]
  exact ⟨by simp only [charged,fixedOrder,Evaluation.extend_eq,Landmark.addTo],
    Evaluation.charge_le (Nat.add_le_add_right (Nat.add_le_add w j) _) q⟩

end Marks

end Orienteering.Binary
