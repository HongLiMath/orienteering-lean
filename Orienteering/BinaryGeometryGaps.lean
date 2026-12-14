import Orienteering.BinaryGeometrySides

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

def oneGap (vs : List V) (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction)
    (x y : V) (e : V × V) :=
  let z := choose (low w r a x e.1) vs
  let h := choose (high w r a y e.2) vs
  (⟨Queries.GapData.mk e.1 e.2 z.out h.out,z.work+h.work+8⟩ : Eval _)

def gapCost (w c j n : Nat) :=
  chooseCost n (sideCost w c j)+chooseCost n (sideCost w c j)+8

theorem Positions.oneGap (p : Positions f k c r) (v : Value k j a β)
    (l : bandWidth k ≤ w) (s : ys.length ≤ n) (x y : V) (e : V × V) :
    (Geometry.oneGap ys w r a x y e).out = Queries.gapData ys (Boundary.slot f x y β e) ∧
      (Geometry.oneGap ys w r a x y e).work ≤ gapCost w c j n := by
  obtain ⟨a₁,t⟩ := choose_spec (p.low v l x y e) s
  obtain ⟨a₂,u⟩ := choose_spec (p.high v l x y e) s
  constructor
  · simp only [Geometry.oneGap,Queries.gapData,a₁,a₂]
    rfl
  exact Nat.add_le_add_right (Nat.add_le_add t u) _

omit [DecidableEq V] in
theorem gap_count (u : Guess V) : (gaps u.steps).length ≤ u.steps.length := by
  cases u with
  | mk _ _ ps =>
    dsimp only
    induction ps with
    | nil => exact Nat.le_refl _
    | cons z ps ih =>
      cases z with
      | gap e => exact Nat.succ_le_succ ih
      | win => exact Nat.le_succ_of_le ih

theorem Positions.gap_list (p : Positions f k c r) (v : Value k j a β)
    (l : bandWidth k ≤ w) (s : ys.length ≤ n) (x y : V)
    (z : guess.steps.length ≤ m) :
    let t := visit (Geometry.oneGap ys w r a x y) (gaps guess.steps)
    t.out = ((gaps guess.steps).map (Boundary.slot f x y β)).map (Queries.gapData ys) ∧
      t.work ≤ visitCost m (gapCost w c j n) := by
  constructor
  · simp only [visit_out,(p.oneGap v l s x y _).1,List.map_map,Function.comp_def]
  · exact visit_work (fun e _ => (p.oneGap v l s x y e).2) (Nat.le_trans (gap_count guess) z)
end Geometry

end Orienteering.Binary
