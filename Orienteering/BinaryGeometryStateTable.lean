import Orienteering.BinaryGeometryNames

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type} [DecidableEq V]
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}
variable {L : DP.Labels V} {test₀ : V → Eval Bool} {A₀ : V → Bool} {α ω : Nat}
variable {guess : Guess V} {owners : V → Eval Bool}
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (Request prepareItem)

/-- The caller retrieves the two states once. Only their past lists and
the initial vertex of the first state are needed for the metric data. -/
def stateTable (par : Parameters) (T : Tables V) (k w : Nat)
    (o x y : V) (p q : Fraction) (xs ys : List V) (u : Guess V) :=
  makeTable T k w o x (select par T k w x p q u) (enters k xs ys) ⟨q,0⟩ (posts x y u)

def stateCost (par : Parameters) (k w : Nat) :=
  makeCost w k (filterCost par k w) (ownerCost k) 0 (2*par.M)

theorem state_table (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (z : Bounded par.M par.U guess)
    (l : (L.past α).length ≤ k) (t : (L.past ω).length ≤ k)
    (o y : V) (nn : 0 ≤ β) :
    let r := stateTable par T k w o (L.vertex α) y p q (L.past α) (L.past ω) guess
    Data w r.out (data par I L α ω o y g β nn guess) 0 ∧ r.work ≤ stateCost par k w :=
  make_table d (select_spec d u e v z _) (owner_spec l t) ⟨v,Nat.le_refl 0⟩ u.outer u.band
    u.distances (posts_bound _ y z) o _ nn

theorem prepared (par : Parameters) (I : Instance V) (L : DP.Labels V)
    (α ω : Nat) (o y : V) (g : Rat) (nn : 0 ≤ β) (m : Nat) (u : Guess V) :
    let s := settings par I L α o y g β u
    let J := data par I L α ω o y g β nn u
    (prepareItem par I L α ω o y g nn m u).out =
      ⟨s,J,u.fixed,board s J u,recover par I L α o y g β u,α,ω,y⟩ := by
  simp only [prepareItem,Evaluation.local_eq,Evaluation.copy_eq,Evaluation.arrange_eq,data_eq]
  rfl
end Geometry

end Orienteering.Binary
