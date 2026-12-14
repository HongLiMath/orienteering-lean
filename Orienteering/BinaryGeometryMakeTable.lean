import Orienteering.BinaryGeometryTables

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

/-- Compute each entry from the original distance and reward tables.
The test for ownership affects only the reward. -/
def makeTable (T : Tables V) (k w : Nat) (o x : V) (test owns : V → Eval Bool)
    (a : Eval Fraction) (xs : List V) :=
  let D := read T k
  let bits := usable D w T.vertices.length o x test a xs
  materialize T.vertices (localDistance D w T.vertices o x test a xs)
    (localPrize (prizes T k) test owns bits)

def makeCost (w k j h t m : Nat) :=
  let c := readCost k
  let i := usableCost w c j t m
  tableCost k (localCost w c j t k m) (rewardCost c j h i)

theorem make_table {owns : V → Eval Bool} (p : Data k T I B) (z : Checks j test A)
    (u : Checks h owns (assigned L α ω)) (v : Value k t a β)
    (l : outerWidth k k ≤ w) (e : bandWidth k ≤ w) (r : distanceWidth k m ≤ w)
    (num : xs.length ≤ m) (o x : V) (nn : 0 ≤ β) :
    let f := makeTable T k w o x test owns a xs
    Data w f.out (localMetric I L α ω o x xs β nn A) 0 ∧
      f.work ≤ makeCost w k j h t m := by
  have pd := read_spec p
  have d := pd.localDistance z v p.size l e r num o x nn L α ω
  have b := pd.usable z v p.size l e num o x
  have y := local_prize (prizes_spec p) z b u nn
  have eq : (localMetric I L α ω o x xs β nn A).vertices = I.vertices :=
    (Boundary.common_profiles (baseMetric I L α ω x A) (axis I o x A) x nn xs).1
  have s := p.size
  have a₀ := Nat.le_trans (initial_width k m) r
  have len := Nat.le_trans (Nat.le_of_eq (congrArg List.length eq)) s
  have t₀ := table_data d y (Nat.le_trans len a₀) r a₀
  have w₀ := table_work d y len
  rw [eq] at t₀ w₀
  simp only [makeTable,p.vertices]
  exact ⟨t₀,w₀⟩
end Geometry

end Orienteering.Binary
