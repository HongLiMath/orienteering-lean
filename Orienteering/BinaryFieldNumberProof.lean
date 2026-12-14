import Orienteering.BinaryFieldNumbers

namespace Orienteering.Binary

namespace Fields
open Bits Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search (Evaluation.Request)
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A φ : V → Bool} {orig u v z : V}
    {test : V → Eval Bool} {rs : List Fraction} {prices : List Rat}
    {us : List (List V)} {fs : List (V → Bool)}
open Discount
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {cfg : Landmarks.Config} {g : Landmarks.Guess V} {β : Rat} {r : Fraction}
variable {d e : Nat}
open Landmarks (settingFor)

theorem capacity_le (d e n k : Nat) : k ≤ capacity d e n k := by
  simp only [capacity]
  omega

omit [DecidableEq V] in
theorem numbers_spec (h : Holds k p R) (I : Instance V) (d e : Nat) :
    let w := capacity d e I.vertices.length k
    let z := numbers d e I.vertices.length k p
    Correct w I R (settingFor d e R) z.out ∧ z.work ≤ numbersCost w := by
  let n := I.vertices.length
  let c := settingFor d e 0
  let w := capacity d e n k
  have eq : w = k+(d+1)+12*(n+1)+128*(n+1)+Accuracy.scale n+c.factor n+
      Accuracy.times n+c.ticks n+(2*c.k+5) := rfl
  have a := extent_value I (Lanes.base h) (show 12*(n+1)+k ≤ w by omega)
  have g := step_value I h (show k+128*(n+1)+Accuracy.scale n ≤ w by omega)
  have r := (Lanes.base h).times (Nat.le_refl (d+1)) (show d+1+k ≤ w by omega)
  have t := extent_value I r (show 12*(n+1)+(d+1+k) ≤ w by omega)
  have b : d+1+k+c.factor n ≤ w := by omega
  have m := (r.divideBy (Nat.le_refl _) b).bound b
  dsimp only [numbers]
  dsimp only [w,n,c] at a g r t m
  refine ⟨⟨h.mono (capacity_le d e n k),a.number,g.number,r.number.mono (by change d+1+k ≤ w; omega),
    t.number,m.number,?_,?_,?_⟩,?_⟩
  · change Accuracy.times n ≤ w
    omega
  · change c.ticks n ≤ w
    omega
  · change 2*c.k+5 ≤ w
    omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add a.work g.work) r.work) t.work) m.work) _

end Fields

end Orienteering.Binary
