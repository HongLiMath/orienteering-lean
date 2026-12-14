import Orienteering.BinaryMarkClip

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

def pivot (T : Tables V) (k b n j h : Nat) (ss : List (Charge V)) (p q : Fraction)
    (f : Landmark.Proposal V) :=
  let a := Geometry.times (10000+j) 10000 ⟨q,0⟩
  let c := clip T k b n (10000+j) h ss a.out f true
  let s := score T k b n (4*h) ss f.anchors c.out
  let w := 100+j+profitWidth k b n (4*h)
  let r := Geometry.le w (Geometry.times w 100 ⟨p,0⟩) s
  (⟨if r.out then c.out else [],a.work+c.work+r.work+10⟩ : Eval _)

def pivotCost (k b n j h : Nat) :=
  let w := 100+j+profitWidth k b n (4*h)
  timesCost (10000+j) 0+clipCost k b n (10000+j) h+
    cmpCost w (timesCost w 0) (scoreCost k b n (4*h))+10

theorem pivot_spec (a : Data k T I B) (s : Holds j p L) (r : Holds j q R)
    (u : Paired (Flow.Matches k b) ss (increments (d.frames I)))
    (c : (increments (d.frames I)).length ≤ n) (g : f.anchors.length ≤ k)
    (t : Landmark.units f ≤ h) :
    let z := pivot T k b n j h ss p q f
    z.out = Landmark.pivot I d R L f ∧ z.work ≤ pivotCost k b n j h ∧
      Evaluation.bulk (Landmark.pivot I d R L f) ≤ 4*h := by
  have x := (Lanes.base r).times (Nat.le_refl 10000) (Nat.le_refl (10000+j))
  obtain ⟨e,w⟩ := clip_spec a x.number u c g t true
  simp only [Evaluation.clip,Evaluation.cut_all] at e
  rw [show ((10000:Nat):Rat) = 10000 from rfl] at e
  have l : (arcs (Landmark.reserve I R f)).length ≤ 4*h := by
    have y := (Landmark.pieces_count I (10000*R) (arcs f.trips).length f.trips).2
    unfold Landmark.reserve
    unfold Landmark.units at t
    omega
  have m := score_spec a u c l g
  have j₀ : 100+j ≤ 100+j+profitWidth k b n (4*h) := Nat.le_add_right ..
  have v := (Lanes.base s).times (Nat.le_refl 100) j₀
  have y := v.le m j₀ (Nat.le_add_left ..)
  unfold Landmark.reserve at y
  refine ⟨?_,?_,?_⟩
  · simp only [pivot,e,y.eq,decide_eq_true_eq,Landmark.pivot,Landmark.reserve]
    rfl
  · simp only [pivot,e]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add x.work w) y.work) _
  have z := Landmark.pivot_count I d R L f
  unfold Landmark.units at t
  unfold Evaluation.bulk
  omega

end Marks

end Orienteering.Binary
