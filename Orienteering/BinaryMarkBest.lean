import Orienteering.BinaryMarkScore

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

def best (z : Input V) (k b j : Nat) (u v : V) (ys : List V) :=
  let n := Evaluation.frameRoom k
  let w := weightWidth k b
  let a := execute z k b j u v ys
  let f := Forest.produce z.table k b z.fixed z.price
  let x := Flow.increments z.table k w f.out.periods
  let t := better z.table k w n (limit k j) x.out (route u v ys) u a.out
  (⟨t.out,a.work+f.work+x.work+t.work+8*(j+1)⟩ : Eval _)

def bestCost (k b n j : Nat) :=
  let w := weightWidth k b
  executeCost k b n j+Forest.produceCost k b+Flow.incrementsCost k w+
    betterCost k w (Evaluation.frameRoom k) (limit k j)+8*(j+1)

theorem best_spec (u v : V) (h : Ready k b z₀ I (Landmark.mark d (route u v ys)))
    (len : ys.length+1 ≤ j) (g : (route u v ys).length ≤ k) (a : 1 ≤ k) :
    let f := best z₀ k b j u v ys
    f.out = Landmark.better I ((Landmark.mark d (route u v ys)).frames I) (route u v ys)
      u (Landmark.execute I d u v ys).1 ∧ f.work ≤ bestCost k b I.vertices.length j := by
  obtain ⟨e,t,r,l⟩ := execute_spec u v h len
  obtain ⟨s,c⟩ := Forest.produce_spec h.data h.fixed h.price
  rw [← Meter.evaluate_eq] at s
  obtain ⟨x,m,y⟩ := Flow.run_increments h.data s h.nonneg
  rw [Meter.evaluate_eq] at x y
  obtain ⟨v₀,d₀⟩ := better_spec h.data x (Nat.le_trans y (Flow.room_le h.data.size)) r l g a u
  simp only [best,e]
  exact ⟨v₀,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t c) m) d₀) _⟩

end Marks

end Orienteering.Binary
