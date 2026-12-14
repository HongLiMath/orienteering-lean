import Orienteering.BinaryFastest

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def nextBid (T : Tables V) (k w : Nat) (r : Snapshot V) :=
  if r.roots.length ≤ 1 then (⟨none,scan k r+6⟩ : Eval (Option (Bid V))) else
    let u := enumerate T k w r
    let t := fastest (bidBits k w) u.out
    ⟨t.out,u.work+t.work+scan k r+6⟩

def nextCost (k w : Nat) :=
  enumerationCost k w + fastestCost (bidBits k w) (k*k+k) + scanCost k w + 6

theorem View.next_spec (a : View I r s) (h : Data k T I B) (f : Bound w s) :
    Maybe (MatchesBid (bidBits k w)) (nextBid T k w r).out (Growth.next I s) ∧
    (nextBid T k w r).work ≤ nextCost k w := by
  obtain ⟨e,u,v⟩ := a.enumerate_spec h f
  have b := a.scan_work h f
  simp only [nextBid,Growth.next,a.roots]
  split
  · exact ⟨.none,Nat.add_le_add_right (Nat.le_trans b (Nat.le_add_left ..)) _⟩
  exact ⟨fastest_spec e,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add u (fastest_work (bidBits k w) v)) b) 6⟩

theorem plus_rep (d : Holds w p x) (h : Holds w q y) :
    Represents (radd (w+1) p q).out (x+y) :=
  radd_correct d.fits h.fits d.rep h.rep

theorem minus_rep (d : Holds w p x) (h : Holds w q y) :
    Represents (rsub (w+1) p q).out (x-y) :=
  rsub_correct d.fits h.fits d.rep h.rep

end Forest

end Orienteering.Binary
