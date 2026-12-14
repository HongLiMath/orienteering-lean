import Orienteering.BinaryMarkTrialPoly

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

def incident (k : Nat) (r : Charge V) (e : V × V) :=
  let x := inList k r.members e.1
  let y := inList k r.members e.2
  (⟨x.out || y.out,x.work+y.work+4⟩ : Eval _)

def incidentCost (k : Nat) := findCost k+findCost k+4

theorem incident_spec (h : Flow.Matches k b r s) :
    Checks (incidentCost k) (incident k r) (fun e => s.mask e.1 || s.mask e.2) := by
  intro e
  simp only [incident,inList_eq,Flow.flag_bit h.mask]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add
    (inList_work e.1 h.mask.len) (inList_work e.2 h.mask.len)) _⟩

def credit (k b : Nat) (H : List (V × V)) (r : Charge V) :=
  let t := Geometry.someTrue (incident k r) H
  let x := Geometry.times (2+b) 2 ⟨r.weight,0⟩
  (⟨if t.out then x.out else zero,t.work+x.work+4⟩ : Eval _)

def creditCost (k b m : Nat) :=
  Geometry.chooseCost m (incidentCost k)+timesCost (2+b) 0+4

theorem credit_spec (h : Flow.Matches k b r s) (l : H.length ≤ m) :
    Value (2+b) (creditCost k b m) (credit k b H r)
      (if Discount.touches s H then 2*s.weight else 0) := by
  obtain ⟨e,c⟩ := (incident_spec h).someTrue l
  have z := (Lanes.base h.weight).times (Nat.le_refl 2) (Nat.le_refl (2+b))
  constructor
  · simp only [credit,e,Discount.touches]
    split
    · exact z.number
    exact Holds.zero _
  exact Nat.add_le_add_right (Nat.add_le_add c z.work) _

def saved (k b n : Nat) (ss : List (Charge V)) (H : List (V × V)) :=
  Flow.total ((2+b+1)*n) (credit k b H) ss

def savedCost (k b n m : Nat) :=
  Flow.sumCost ((2+b+1)*n) n (creditCost k b m)

theorem saved_spec (h : Paired (Flow.Matches k b) ss bs) (f : bs.length ≤ n) (l : H.length ≤ m) :
    Value ((2+b+1)*n) (savedCost k b n m) (saved k b n ss H) (earned bs H) := by
  have e := Flow.sum_spec (read:=credit k b H)
    (value:=fun s : Discount.Block V => if Discount.touches s H then 2*s.weight else 0)
    (b:=2+b) (c:=creditCost k b m) h
    (fun _ _ d => ⟨(credit_spec d l).number,(credit_spec d l).work⟩) f
  exact ⟨e.1,e.2⟩

end Marks

end Orienteering.Binary
