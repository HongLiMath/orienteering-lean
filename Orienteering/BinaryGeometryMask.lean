import Orienteering.BinaryGeometryEnvelope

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

def atPost (D : V → V → Eval Fraction) (w n : Nat)
    (r : V → Eval Fraction) (a : Eval Fraction) (v z : V) :=
  let u := near w r a z v
  let d := le w (D z v) (times w 500 a)
  let h := within D w n a z v
  (⟨(!u.out || d.out) && h.out,u.work+d.work+h.work+8⟩ : Eval _)

def postCost (w c i j : Nat) :=
  nearCost w i j+cmpCost w c (timesCost w j)+withinCost w c j+8

theorem at_post (p : Distances I k c D) (pos : Positions f k i r) (v : Value k j a β)
    (s : I.vertices.length ≤ n) (l : outerWidth k n ≤ w) (e : bandWidth k ≤ w) (x : V) :
    Checks (postCost w c i j) (atPost D w I.vertices.length r a x)
      (fun z=>Boundary.keep I f z β x && decide (I.d z x ≤ Boundary.envelope I β)) := by
  intro z
  obtain ⟨eq,t⟩ := pos.near v e z x
  have z₁ := p.within v s l z x
  have u : 500+k ≤ w := by unfold outerWidth at l;omega
  have d : Test (cmpCost w c (timesCost w j)) (le w (D z x) (times w 500 a))
      (I.d z x ≤ 500*β) := (p z x).le (v.times (Nat.le_refl 500) u) (by omega) u
  simp only [atPost,Boundary.keep,eq,z₁.eq,d.eq]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t d.work) z₁.work) _⟩

def mask (D : V → V → Eval Fraction) (w n : Nat)
    (r : V → Eval Fraction) (a : Eval Fraction) (xs : List V) (v : V) :=
  every (atPost D w n r a v) xs

def maskCost (w c i j m : Nat) := chooseCost m (postCost w c i j)

theorem mask_spec (p : Distances I k c D) (pos : Positions f k i r) (v : Value k j a β)
    (s : I.vertices.length ≤ n) (l : outerWidth k n ≤ w) (e : bandWidth k ≤ w)
    (num : xs.length ≤ m) :
    Checks (maskCost w c i j m) (mask D w I.vertices.length r a xs)
      (Boundary.mask I f xs β) :=
  fun x => (at_post p pos v s l e x).every num

end Geometry

end Orienteering.Binary
