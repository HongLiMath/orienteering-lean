import Orienteering.BinarySlack

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def joinBid (T : Tables V) (k w : Nat) (r : Snapshot V) (x y : V) :=
  let d := slack T k w r x y
  let z := half (gapBits k w) d.out
  let u := equal (gapBits k w+1) d.out zero
  let b : Option (Bid V) :=
    if (r.atV x).rep = (r.atV y).rep then none
    else if r.active x ∧ r.active y then some (z.out,.join x y)
    else if r.active x ∨ r.active y ∨ u.out = true then some (d.out,.join x y)
    else none
  (⟨b,d.work+z.work+u.work+8*scan k r+24⟩ : Eval _)

def joinBidCost (k w : Nat) :=
  slackCost k w+cost (bidBits k w+1)+cost (gapBits k w+1)+8*scanCost k w+24

omit [DecidableEq V] in
theorem matched (e : Event V) (a : Holds w p x) :
    Maybe (MatchesBid w) (some (p,e)) (some (x,e)) := .some ⟨a,rfl⟩

theorem View.join_bid (a : View I r s) (h : Data k T I B) (f : Bound w s) (x y : V) :
    Maybe (MatchesBid (bidBits k w)) (joinBid T k w r x y).out (Growth.link I s x y) := by
  have d := a.slack_holds h f x y
  have e := d.eq (Holds.zero _)
  simp only [joinBid,Growth.link,(a.cell x).rep,(a.cell y).rep,a.active,e]
  split
  · exact .none
  split
  · exact matched (.join x y) (half_holds d)
  split
  · exact matched (.join x y) (d.mono (Nat.le_succ _))
  · exact .none

theorem View.join_bid_work (a : View I r s) (h : Data k T I B) (f : Bound w s) (x y : V) :
    (joinBid T k w r x y).work ≤ joinBidCost k w := by
  let p := (slack T k w r x y).out
  have l := Nat.add_le_add (a.slack_work h f x y) (half_work (gapBits k w) p)
  have d := Nat.add_le_add l (Rel.work .eq (gapBits k w+1) p zero)
  exact Nat.add_le_add_right (Nat.add_le_add d (Nat.mul_le_mul_left _ (a.scan_work h f))) 24

def expire (k : Nat) (r : Snapshot V) (v : V) :=
  let a := r.atV (r.atV v).rep
  let b : Option (Bid V) :=
    if r.active v ∧ a.fixed = false then some (a.cash,.deactivate v) else none
  (⟨b,5*scan k r+12⟩ : Eval _)

theorem View.expire (a : View I r s) (f : Bound w s) (k : Nat) (v : V) :
    Maybe (MatchesBid (bidBits k w)) (Forest.expire k r v).out (Growth.expiry s v) := by
  simp only [Forest.expire,Growth.expiry,(a.cell v).rep,(a.cell (s.rep v)).fixed,a.active]
  split
  · exact .some ⟨(a.cash f _).mono (by unfold bidBits gapBits; omega),rfl⟩
  · exact .none

end Forest

end Orienteering.Binary
