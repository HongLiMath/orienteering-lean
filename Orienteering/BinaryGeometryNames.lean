import Orienteering.BinaryGeometryOwner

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

def positions (par : Parameters) (T : Tables V) (k w : Nat) (o x y : V)
    (p q : Fraction) (u : Guess V) :=
  coordinate (read T k) w T.vertices.length o x (select par T k w x p q u) ⟨q,0⟩ (posts x y u)

def posCost (par : Parameters) (k w : Nat) :=
  coordCost w (readCost k) (filterCost par k w) 0 (2*par.M)

def originalNames (par : Parameters) (T : Tables V) (k w : Nat) (o x y : V)
    (p q : Fraction) (u : Guess V) :=
  let test := select par T k w x p q u
  let bits := usable (read T k) w T.vertices.length o x test ⟨q,0⟩ (posts x y u)
  restore x test bits T.vertices

def nameCost (par : Parameters) (k w : Nat) :=
  restoreCost (usableCost w (readCost k) (filterCost par k w) 0 (2*par.M))
    (filterCost par k w) k

theorem positions_spec (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (z : Bounded par.M par.U guess) (o x y : V) :
    Positions (coord I o x (posts x y guess) β (trim par I x g β guess))
      k (posCost par k w) (positions par T k w o x y p q guess) := by
  rw [positions,d.vertices]
  exact (read_spec d).coordinate (select_spec d u e v z x) ⟨v,Nat.le_refl 0⟩
    d.size u.outer u.band (posts_bound x y z) o x

theorem names_spec (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (z : Bounded par.M par.U guess) (o x y : V) :
    let r := originalNames par T k w o x y p q guess
    r.out = Queries.names I.vertices (restoreAt I o x (posts x y guess) β
      (trim par I x g β guess)) ∧ r.work ≤ nameCost par k w := by
  have a₀ := select_spec d u e v z x
  have b₀ := (read_spec d).usable a₀ (a:=⟨q,0⟩) ⟨v,Nat.le_refl 0⟩
    d.size u.outer u.band (posts_bound x y z) o x
  simp only [originalNames,d.vertices]
  exact restore_spec a₀ b₀ d.size
end Geometry

end Orienteering.Binary
