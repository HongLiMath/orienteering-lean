import Orienteering.BinaryGeometryLocalDistance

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

def prizes (T : Tables V) (k : Nat) (v : V) := lookup k v T.prize

theorem prizes_spec (d : Data k T I B) : Positions I.w k (readCost k) (prizes T k) :=
  fun v => ⟨⟨d.prize v,d.raw.prize v⟩,Nat.le_trans (lookup_work ..) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_trans d.prize_len (Nat.le_add_left ..))) _)⟩

def restrict (r : V → Eval Fraction) (test : V → Eval Bool) (x : V) :=
  let b := test x
  let z := r x
  (⟨if b.out then z.out else Binary.zero,b.work+z.work+4⟩ : Eval _)

omit [DecidableEq V] in
theorem Positions.restrict (d : Positions f k c r) (p : Checks j test A) :
    Positions (fun x=>if A x then f x else 0) k (projectCost c j) (Geometry.restrict r test) := by
  intro x
  obtain ⟨e,t⟩ := p x
  constructor
  · simp only [Geometry.restrict,e]
    split
    · exact (d x).number
    exact Holds.zero k
  · simp only [Geometry.restrict,projectCost]
    have h := (d x).work
    omega

def localPrize (r : V → Eval Fraction) (test owns bits : V → Eval Bool) :=
  restrict (restrict (restrict r test) owns) bits

def rewardCost (c j h i : Nat) := projectCost (projectCost (projectCost c j) h) i

theorem local_prize {owns : V → Eval Bool} (d : Positions I.w k c r) (p : Checks j test A)
    (q : Checks i test₀ (available I o x₀ xs β A)) (u : Checks h owns (assigned L α ω))
    (nn : 0 ≤ β) :
    Positions (localMetric I L α ω o x₀ xs β nn A).w k (rewardCost c j h i)
      (localPrize r test owns test₀) := by
  have y := ((d.restrict p).restrict u).restrict q
  intro v
  rw [localMetric,(Boundary.common_profiles (baseMetric I L α ω x₀ A) (axis I o x₀ A) x₀ nn xs).2]
  exact y v
end Geometry

end Orienteering.Binary
