import Orienteering.BinaryMarkEntries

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

def slice (T : Tables V) (k w : Nat) (p : Fraction) (x : V) :
    List (V × V) → Eval (V × List (V × V) × List (V × V))
  | [] => ⟨(x,[],[]),1⟩
  | e::es =>
    let r := Geometry.read T k e.1 e.2
    let a := Geometry.le w ⟨p,0⟩ r
    if a.out then ⟨(e.2,[e],es),a.work+6⟩ else
      let b := Geometry.sub w ⟨p,0⟩ r
      let z := slice T k w b.out e.2 es
      ⟨(z.out.1,e::z.out.2.1,z.out.2.2),a.work+b.work+z.work+8⟩

def edgeCost (k w : Nat) :=
  cmpCost w 0 (readCost k)+Geometry.sumCost w 0 (readCost k)+8

/-- A running difference needs one extra bit plus the width of the next
edge. Only the edges that are still to be read need a reservation. -/
theorem slice_spec (h : Data k T I B) (s : Holds b p L)
    (room : b+es.length*(k+1) ≤ w) (u : V) :
    let z := slice T k w p u es
    z.out = Landmark.slice I L u es ∧ z.work ≤ es.length*edgeCost k w+1 := by
  induction es generalizing p b L u with
  | nil => simp [slice,Landmark.slice]
  | cons e es ih =>
    rw [List.length_cons,Nat.succ_mul] at room
    have r := read_spec h e.1 e.2
    have a := (Lanes.base s).le r (show b ≤ w by omega) (by omega)
    have f := (Lanes.base s).sub r (show b+k+1 ≤ w by omega)
    obtain ⟨z,g⟩ := ih f.number (by omega) e.2
    have c := a.work
    have j := f.work
    simp only [slice,Landmark.slice,a.eq,decide_eq_true_eq,metric,List.length_cons,Nat.succ_mul,z]
    split
    · exact ⟨rfl,by dsimp only; unfold edgeCost;omega⟩
    exact ⟨rfl,by dsimp only; unfold edgeCost at *;omega⟩

end Marks

end Orienteering.Binary
