import Orienteering.BinaryMarkUnique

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

def allowed (T : Tables V) (k : Nat) (u v : V) (ys : List V) (p : Fraction) :=
  let x := Geometry.every (inside T k u p) (route u v ys)
  (⟨decide (ys.length+1 ≤ T.vertices.length+1) && x.out,x.work+16*(k+1)⟩ : Eval _)

def allowedCost (k : Nat) := Geometry.chooseCost k (bandCost k)+16*(k+1)

theorem allowed_spec (h : Data k T I B) (s : Holds k p R)
    (l : (route u v ys).length ≤ k) (A : V → Bool) (lam : Rat) :
    let a := allowed T k u v ys p
    let d := Landmark.base I A lam u R
    a.out = Landmark.allowed (Landmark.localize I d u R) u v ys ∧ a.work ≤ allowedCost k := by
  obtain ⟨e,c⟩ := (inside_spec h s u).every l
  simp only [allowed,h.vertices,e]
  exact ⟨rfl,Nat.add_le_add_right c _⟩

def entries (T : Tables V) (k b N : Nat) (x y u v : V) (ys : List V)
    (p q a : Fraction) (ok : ∃ I B, Data k T I B) :=
  let z := setup T x y u (route u v ys) p q a
  let e := allowed T k u v ys p
  let r := options z k b k N u v ys p ok
  (⟨if e.out then r.out else [],e.work+r.work+12*(k+1)⟩ : Eval _)

def entriesCost (k b n N : Nat) := allowedCost k+optionsCost k b n k N+12*(k+1)

theorem entries_spec (h : Data k T I 0) (s : Holds k p R) (r : Holds k q (Accuracy.extent I R))
    (t : Holds b a lam) (pos : 0 ≤ lam) (ok : ∃ I B, Data k T I B) (x y u v : V)
    (len : ys.length ≤ 2*j+1) (w : 2*j+5 ≤ k) (N : Nat) :
    let f := entries T k b N x y u v ys p q a ok
    f.out = Landmark.rowsAt I (terminals x y) lam R u v ys N j ∧
      f.work ≤ entriesCost k b I.vertices.length N := by
  have l : (route u v ys).length+2 ≤ k := by
    simp only [route,List.length_append,List.length_cons,List.length_nil];omega
  have g : (route u v ys).length ≤ k := by omega
  have z := setup_spec h s r t pos x y u l
  obtain ⟨e,c⟩ := allowed_spec h s g (terminals x y) lam
  obtain ⟨o,d,_⟩ := options_spec u v z s ok (show ys.length+1 ≤ k by omega) g (by omega) N
  simp only [entries,e,single_row I (terminals x y) lam R u v len N,o]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add c d) _⟩

open Poly
theorem entries_poly {k b : Nat → Nat} (pk : Poly k) (pb : Poly b) (N : Nat) :
    Poly fun i => entriesCost (k i) (b i) i N :=
  let a := pk.plus (constant 1)
  (((Geometry.chooseCost_poly pk (band_poly pk)).plus ((constant 16).times a)).plus
    (options_poly pk pb pk N)).plus ((constant 12).times a)

end Marks

end Orienteering.Binary
