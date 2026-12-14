import Orienteering.BinaryMarkExecute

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

def clearTest (k : Nat) (pins : List V) (r : Charge V) :=
  let z := Geometry.someTrue (inList k r.members) pins
  (⟨!z.out,z.work+2⟩ : Eval _)

def score (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) (pins : List V)
    (ts : List (Trip V)) :=
  let z := Geometry.choose (clearTest k pins) ss
  let t := profit T k b n m z.out (arcs ts)
  (⟨t.out,z.work+t.work+8*(m+1)⟩ : Eval _)

def scoreCost (k b n m : Nat) :=
  Geometry.chooseCost n (Geometry.chooseCost k (findCost k)+2)+profitCost k b n m+8*(m+1)

theorem clear_spec (h : Paired (Flow.Matches k b) ss bs) (l : bs.length ≤ n)
    (g : pins.length ≤ k) :
    Paired (Flow.Matches k b) (Geometry.choose (clearTest k pins) ss).out (Landmark.clear pins bs) ∧
    (Geometry.choose (clearTest k pins) ss).work ≤
      Geometry.chooseCost n (Geometry.chooseCost k (findCost k)+2) := by
  unfold Landmark.clear
  apply choose_paired h l
  intro x y d
  have e : Checks (findCost k) (inList k x.members) y.mask := by
    intro z
    exact ⟨by rw [inList_eq,Flow.flag_bit d.mask],inList_work z d.mask.len⟩
  obtain ⟨t,a⟩ := e.someTrue g
  simp only [clearTest,Batch.pin,t]
  exact ⟨trivial,Nat.add_le_add_right a _⟩

theorem score_spec (h : Data k T I B) (u : Paired (Flow.Matches k b) ss (increments fs))
    (f : (increments fs).length ≤ n) (l : (arcs ts).length ≤ m) (g : pins.length ≤ k) :
    Value (profitWidth k b n m) (scoreCost k b n m) (score T k b n m ss pins ts)
      (Landmark.score I fs pins ts) := by
  obtain ⟨x,c⟩ := clear_spec u f g
  have p := profit_spec h x (Nat.le_trans (List.length_filter_le ..) f) l
  exact ⟨p.number,Nat.add_le_add_right (Nat.add_le_add c p.work) _⟩

def better (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) (pins : List V) (u : V)
    (ans : Landmark.Result V) :=
  let a := score T k b n m ss pins ans.1
  let c := score T k b n m ss [u] ans.2
  let x := Geometry.le (profitWidth k b n m) a c
  let f := if x.out then Landmark.Proposal.mk [u] ans.2 else Landmark.Proposal.mk pins ans.1
  (⟨f,x.work+5⟩ : Eval _)

def betterCost (k b n m : Nat) :=
  cmpCost (profitWidth k b n m) (scoreCost k b n m) (scoreCost k b n m)+5

theorem better_spec (h : Data k T I B) (p : Paired (Flow.Matches k b) ss (increments fs))
    (f : (increments fs).length ≤ n) (l : (arcs ans.1).length ≤ m) (r : (arcs ans.2).length ≤ m)
    (g : pins.length ≤ k) (a : 1 ≤ k) (u : V) :
    let x := better T k b n m ss pins u ans
    x.out = Landmark.better I fs pins u ans ∧ x.work ≤ betterCost k b n m := by
  have v := (score_spec h p f l g).le (score_spec h p f r (show [u].length ≤ k from a))
    (Nat.le_refl _) (Nat.le_refl _)
  simp only [better,Landmark.better,v.eq,decide_eq_true_eq]
  exact ⟨trivial,Nat.add_le_add_right v.work _⟩

end Marks

end Orienteering.Binary
