import Orienteering.BinaryGeometryLocal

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

theorem prepare_spec (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (z : Bounded par.M par.U guess)
    (l : (L.past α).length ≤ k) (t : (L.past ω).length ≤ k)
    (o y : V) (nn : 0 ≤ β) (m : Nat) :
    let r := prepare par T k w o (L.vertex α) y p q (L.past α) (L.past ω) guess
    Correct w r.out (prepareItem par I L α ω o y g nn m guess).out ∧
      r.work ≤ prepCost par k w := by
  let x := L.vertex α
  have req : (prepareItem par I L α ω o y g nn m guess).out =
      record par I L α ω o y g nn guess := prepared ..
  have sz : (record par I L α ω o y g nn guess).data.vertices = I.vertices := data_size ..
  obtain ⟨a₁,b₁⟩ := state_table d u e v z l t o y nn
  obtain ⟨a₂,b₂⟩ := anchors_spec d.size z
  have pos := positions_spec d u e v z o x y
  have vv : Value k 0 ⟨q,0⟩ β := ⟨v,Nat.le_refl 0⟩
  obtain ⟨a₃,b₃⟩ := pos.permit vv u.band (posts_bound x y z) d.size
  obtain ⟨a₄,b₄⟩ := pos.gap_list (guess:=guess) vv u.band d.size x y z.2.2.1
  obtain ⟨a₅,b₅⟩ := names_spec d u e v z o x y
  simp only [req,prepare,d.vertices]
  constructor
  · constructor
    · exact a₁
    · rw [sz]
      exact a₂
    · rw [sz,record_edges]
      exact a₃
    · rw [sz,record_gaps]
      exact a₄
    · rw [sz]
      exact a₅
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add b₁ b₂) b₃) b₄) b₅) _
end Geometry

end Orienteering.Binary
