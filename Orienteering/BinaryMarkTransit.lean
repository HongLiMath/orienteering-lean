import Orienteering.BinaryMarkSwap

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

open Evaluation (bulk charged joinRows appendCost)

def transit (T : Tables V) (k b n j h : Nat) (left right : List (Charge V)) (p q : Fraction)
    (f f' : Landmark.Proposal V) :=
  let a := pivot T k b n j h left p q f
  let x := clip T k b n j h left p f false
  let y := clip T k b n j h right p f' false
  let l := swap T k b n (8*h) left f.anchors x.out f.anchors a.out
  let r := swap T k b n (8*h) left f'.anchors y.out f.anchors a.out
  charged (a.work+x.work+y.work+12) (joinRows l r)

def transitCost (k b n j h : Nat) :=
  let c := clipCost k b n j h
  let r := swapCost k b n (8*h)
  pivotCost k b n j h+c+c+12+appendCost r r+4

theorem transit_spec {f' : Landmark.Proposal V} {ss' : List (Charge V)}
    (a : Data k T I B) (s : Holds j p L) (r : Holds j q R)
    (u : Paired (Flow.Matches k b) ss (increments (d.frames I)))
    (v : Paired (Flow.Matches k b) ss' (increments (Landmark.Settings.frames {d with price:=lam} I)))
    (c : (increments (d.frames I)).length ≤ n)
    (c' : (increments (Landmark.Settings.frames {d with price:=lam} I)).length ≤ n)
    (g : f.anchors.length ≤ k) (t : Landmark.units f ≤ h)
    (g' : f'.anchors.length ≤ k) (t' : Landmark.units f' ≤ h) :
    let z := transit T k b n j h ss ss' p q f f'
    z.out = Landmark.transit I d lam R L f f' ∧ Evaluation.Fits z (transitCost k b n j h) := by
  obtain ⟨e,w,m⟩ := pivot_spec a s r u c g t
  obtain ⟨x,y,l⟩ := short_spec a s u c g t
  obtain ⟨x',y',l'⟩ := short_spec (d:={d with price:=lam}) a s v c' g' t'
  obtain ⟨o,z⟩ := swap_spec a u c g g
    (show bulk (Landmark.short I d L f)+bulk (Landmark.pivot I d R L f) ≤ 8*h by omega)
  obtain ⟨o',z'⟩ := swap_spec a u c g' g
    (show bulk (Landmark.short I {d with price:=lam} L f')+
      bulk (Landmark.pivot I d R L f) ≤ 8*h by omega)
  dsimp only [transit]
  rw [e,x,x']
  exact ⟨by simp only [charged,joinRows,o,o',Landmark.transit],
    Evaluation.charge_le (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add w y) y') _)
      (Evaluation.join_le z z')⟩

end Marks

end Orienteering.Binary
