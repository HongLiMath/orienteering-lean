import Orienteering.BinaryGeometryRadius

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type}
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}

def nearAny (D : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction) (xs : List V) (z : V) :=
  someTrue (fun x => le w (D x z) a) xs

def anyCost (w c j m : Nat) := chooseCost m (cmpCost w c j)

theorem near_any (d : Distances I k c D) (v : Value b j a g)
    (l : k ≤ w) (r : b ≤ w) (num : xs.length ≤ m) (z : V) :
    (nearAny D w a xs z).out = xs.any (fun u => decide (I.d u z ≤ g)) ∧
    (nearAny D w a xs z).work ≤ anyCost w c j m := by
  have a₁ : Checks (cmpCost w c j) (fun x=>le w (D x z) a)
      (fun x=>decide (I.d x z ≤ g)) :=
    fun x => ⟨((d x z).le v l r).eq,((d x z).le v l r).work⟩
  exact a₁.someTrue num

def trimVertex (par : Parameters) (D : V → V → Eval Fraction)
    (w n : Nat) (x : V) (a b : Eval Fraction) (xs ys : List V) (v : V) :=
  let t := within D w n b x v
  let y := nearAny D w (radius par w a) xs v
  let z := nearAny D w (sample par w a) ys v
  (⟨t.out && (!y.out || z.out),t.work+y.work+z.work+8⟩ : Eval _)

def trimCost (w c i j m n : Nat) :=
  withinCost w c j+anyCost w c (reachCost w i) m+anyCost w c (divideByCost w i) n+8

theorem trim_vertex {guess : Guess V} (h : Distances I k c D)
    (gp : Value k i a g) (bp : Value k j d β)
    (sz : I.vertices.length ≤ n) (l : outerWidth k n ≤ w)
    (t : reachWidth par k ≤ w) (cs : (centres guess.steps).length ≤ m)
    (fs : guess.fine.length ≤ b) (x : V) :
    Checks (trimCost w c i j m b)
      (trimVertex par D w I.vertices.length x a d (centres guess.steps) guess.fine)
      (trim par I x g β guess) := by
  intro v
  have r := h.within bp sz l x v
  have z : k ≤ w := by unfold outerWidth at l;omega
  have e : sampleWidth par k ≤ w := by unfold reachWidth at t;omega
  obtain ⟨a₁,u₁⟩ := near_any h (radius_value gp t) z t cs v
  obtain ⟨a₂,u₂⟩ := near_any h (sample_value gp e) z e fs v
  simp only [trimVertex,trim,Discount.Carve.keep,a₁,a₂,r.eq]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add r.work u₁) u₂) _⟩

end Geometry

end Orienteering.Binary
