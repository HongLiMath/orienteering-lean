import Orienteering.BinaryMarkLedgerPoly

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

def scan (z : Input V) (k b : Nat) (cheap : Bool) (H qs : List (V × V)) :=
  let f := charges z k b
  let r := ledger z k b f.out.2 cheap H qs
  (⟨r.out,f.work+r.work+6⟩ : Eval _)

def scanCost (k b n m j : Nat) :=
  chargesCost k b + (j*entryCost k b n (m+j*k)+1)+6

theorem scan_spec (h : Ready k b z₀ I d) (cheap : Bool) (s : H.length ≤ m) (t : qs.length ≤ j) :
    let z := scan z₀ k b cheap H qs
    z.out = Landmark.ledger I d cheap H qs ∧
      z.work ≤ scanCost k b I.vertices.length m j := by
  obtain ⟨_,a,c,f⟩ := charges_spec h
  have e := Nat.add_le_add s (Nat.mul_le_mul_right k t)
  obtain ⟨r,g⟩ := ledger_spec h a f cheap e
  exact ⟨r,Nat.add_le_add_right (Nat.add_le_add c
    (Nat.le_trans g (Nat.add_le_add_right (Nat.mul_le_mul_right _ t) _))) _⟩

open Poly
theorem scan_poly {k b n m j : Nat → Nat} (pk : Poly k) (pb : Poly b) (pn : Poly n)
    (pm : Poly m) (pj : Poly j) : Poly fun i => scanCost (k i) (b i) (n i) (m i) (j i) :=
  let c := entryCost_poly pk pb pn (pm.plus (pj.times pk))
  ((chargesCost_poly pk pb).plus ((pj.times c).plus (constant 1))).plus (constant 6)

end Marks

end Orienteering.Binary
