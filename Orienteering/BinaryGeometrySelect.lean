import Orienteering.BinaryGeometryMakeTable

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

structure Enough (par : Parameters) (k w : Nat) : Prop where
  outer : outerWidth k k ≤ w
  band : bandWidth k ≤ w
  distances : distanceWidth k (2*par.M) ≤ w
  radius : reachWidth par k ≤ w

def needed (par : Parameters) (k : Nat) :=
  outerWidth k k+bandWidth k+distanceWidth k (2*par.M)+reachWidth par k

theorem enough (h : needed par k ≤ w) : Enough par k w := by
  unfold needed at h
  constructor <;> omega

theorem Enough.le (h : Enough par k w) : k ≤ w :=
  Nat.le_trans (initial_width ..) h.distances

def filterCost (par : Parameters) (k w : Nat) :=
  trimCost w (readCost k) 0 0 (par.M*par.M) par.U

def select (par : Parameters) (T : Tables V) (k w : Nat) (x : V) (p q : Fraction) (u : Guess V) :=
  trimVertex par (read T k) w T.vertices.length x ⟨p,0⟩ ⟨q,0⟩ (centres u.steps) u.fine

theorem select_spec (d : Data k T I B) (u : Enough par k w) (e : Holds k p g) (v : Holds k q β)
    (z : Bounded par.M par.U guess) (x : V) :
    Checks (filterCost par k w) (select par T k w x p q guess) (trim par I x g β guess) := by
  have c := Nat.le_trans (Evaluation.centres_size z.2.2.2) (Nat.mul_le_mul_right _ z.2.2.1)
  rw [select,d.vertices]
  exact trim_vertex (guess := guess) (read_spec d) ⟨e,Nat.le_refl 0⟩ ⟨v,Nat.le_refl 0⟩
    d.size u.outer u.radius c z.2.1 x
end Geometry

end Orienteering.Binary
