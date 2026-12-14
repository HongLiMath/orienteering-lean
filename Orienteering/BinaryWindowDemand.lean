import Orienteering.BinaryWindowPack

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

def outsideSet (k : Nat) (xs : List V) (v : V) :=
  let t := inList k xs v
  (⟨!t.out,t.work+1⟩ : Eval _)

theorem outside_set (z : xs.length ≤ k) :
    Checks (findCost k+1) (outsideSet k xs) (fun v=>decide (v ∉ xs)) := by
  intro v
  simp only [outsideSet,inList_eq]
  exact ⟨by simp,Nat.add_le_add_right (inList_work v z) _⟩

def closePair (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction) (e : V × V) :=
  Geometry.lt w (A e.1 e.2) (Geometry.times w 2 a)

def pairCost (w c j : Nat) := cmpCost w c (timesCost w j)

omit [DecidableEq V] in
theorem close_pair (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : 2+b ≤ w) :
    Checks (pairCost w c j) (closePair A w a) (fun e=>decide (I.d e.1 e.2 < 2*g)) := by
  intro e
  have a₀ := (d e.1 e.2).lt (v.times (Nat.le_refl 2) t) l t
  exact ⟨a₀.eq,a₀.work⟩

def demands (k : Nat) (xs : List V) (qs : List (V × V)) :=
  Geometry.choose (fun e : V × V => inList k xs e.1) qs

theorem demands_spec (h : xs.length ≤ k) (e : qs.length ≤ m) :
    (demands k xs qs).out = qs.filter (fun z => Carve.occurs xs z.1) ∧
      (demands k xs qs).work ≤ Geometry.chooseCost m (findCost k) :=
  Geometry.choose_spec (fun _ => ⟨inList_eq ..,inList_work _ h⟩) e

end Windows

end Orienteering.Binary
