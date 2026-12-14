import Orienteering.BinaryMarkBounds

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

def prefer (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) (ts us : List (Trip V)) :=
  let a := profit T k b n m ss (arcs ts)
  let c := profit T k b n m ss (arcs us)
  let r := Geometry.le (profitWidth k b n m) a c
  (⟨if r.out then us else ts,r.work+8⟩ : Eval _)

def preferCost (k b n m : Nat) :=
  cmpCost (profitWidth k b n m) (profitCost k b n m) (profitCost k b n m)+8

theorem prefer_spec (h : Data k T I B) (u : Paired (Flow.Matches k b) ss bs)
    (f : bs.length ≤ n) (l : (arcs ts).length ≤ m) (r : (arcs us).length ≤ m) :
    let v := prefer T k b n m ss ts us
    v.out = Landmark.choose I bs ts us ∧ v.work ≤ preferCost k b n m ∧
      (arcs (Landmark.choose I bs ts us)).length ≤ m := by
  have a := (profit_spec h u f l).le (profit_spec h u f r) (Nat.le_refl _) (Nat.le_refl _)
  simp only [prefer,Landmark.choose,a.eq,decide_eq_true_eq]
  refine ⟨True.intro,Nat.add_le_add_right a.work _,?_⟩
  split <;> assumption

def limit (k j : Nat) := j*k+j*k+1

/-- The two ways of closing trips use the same first pass.  Their
arc counts fit the same bound, including the last edge back to u. -/
theorem options_size (h : Data k T I B) (d : Landmark.Settings V) (u v : V)
    (l : qs.length ≤ j) :
    let log := Landmark.ledger I d true [] qs
    let ts := Landmark.hits log
    let H := arcs ts
    let back := Landmark.ledger I d false H (Landmark.served ts)
    let rest := Landmark.ledger I d false H (Landmark.misses log)
    let full := Landmark.ledger I d false [] qs
    (arcs (Landmark.paired ts (Landmark.hits back))).length ≤ limit k j ∧
      (arcs (Landmark.tour u v (Landmark.insertTrips log (Landmark.hits rest)))).length ≤ limit k j ∧
      (arcs (Landmark.tour u v (Landmark.hits full))).length ≤ limit k j := by
  intro log ts H back rest full
  obtain ⟨a,c,e⟩ := pass_lengths h d l
  refine ⟨Nat.le_trans (pair_length ..) (Nat.le_trans (Nat.add_le_add e
    (used_length h d false H a)) (Nat.le_succ _)),?_,?_⟩
  · rw [tour_length]
    exact Nat.succ_le_succ (Nat.le_trans (insert_length ..)
      (Nat.add_le_add e (used_length h d false H c)))
  rw [tour_length]
  exact Nat.succ_le_succ (Nat.le_trans (used_length h d false [] l) (Nat.le_add_right ..))

end Marks

end Orienteering.Binary
