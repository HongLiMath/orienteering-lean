import Orienteering.BinaryMarkBest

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

def member (T : Tables V) (k : Nat) (u : V) (p : Fraction) (v : V) :=
  Geometry.le k (Geometry.read T k u v) ⟨p,0⟩

def memberCost (k : Nat) := cmpCost k (readCost k) 0

theorem member_spec (h : Data k T I B) (s : Holds k p R) (u : V) :
    Checks (memberCost k) (member T k u p) (Landmark.ball I u R) := by
  intro v
  have z := (read_spec h u v).le (Lanes.base s) (Nat.le_refl k) (Nat.le_refl k)
  exact ⟨z.eq,z.work⟩

def rings (z : Input V) (k b N : Nat) (u : V) (p : Fraction)
    (ok : ∃ I B, Data k z.table I B) :=
  let f := Forest.produce z.table k b z.fixed z.price
  let q := Geometry.times (100+k) 100 ⟨p,0⟩
  let r := Reserves.closeRings z.table k (100+k) (weightWidth k b) (memberCost k) N
    (Mixing.instanceOf z.table k ok) f.out q.out (fun v => (member z.table k u p v).out)
  (⟨r.out,f.work+q.work+r.work+8⟩ : Eval _)

def ringsCost (k b n N : Nat) :=
  Forest.produceCost k b+timesCost (100+k) 0+
    Reserves.closeCost n k (100+k) (weightWidth k b) (memberCost k) N+8

theorem rings_spec (h : Ready k b z₀ I d) (s : Holds k p R)
    (ok : ∃ I B, Data k z₀.table I B) (u : V) (N : Nat) :
    let r := rings z₀ k b N u p ok
    let xs := Loops.catalogAt I d.fixed d.price (100*R) (Landmark.ball I u R) N
    r.out = xs ∧ r.work ≤ ringsCost k b I.vertices.length N ∧
      xs.length ≤ (Reserve.choices I.vertices.length)^N := by
  obtain ⟨x,t⟩ := Forest.produce_spec h.data h.fixed h.price
  rw [← Meter.evaluate_eq] at x
  have q := (Lanes.base s).times (Nat.le_refl 100) (Nat.le_refl (100+k))
  have e : (fun v => (member z₀.table k u p v).out) = Landmark.ball I u R :=
    funext fun v => (member_spec h.data s u v).1
  obtain ⟨a,w⟩ := Reserves.close_spec h.data x h.nonneg q.number (Landmark.ball I u R)
    (memberCost k) N
  simp only [rings,Mixing.instance_eq h.data ok,e]
  rw [Evaluation.close_eq] at a
  exact ⟨a,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t q.work) w) _,
    Loops.catalog_size I d.fixed h.nonneg _ _ _⟩

end Marks

end Orienteering.Binary
