import Orienteering.BinaryGeometryPacket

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

theorem prepare_for_schedule (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (z : Bounded par.M par.U guess) (l : (L.past α).length ≤ k)
    (t : (L.past ω).length ≤ k) (o y : V) (nn : 0 ≤ β) (m : Nat) :
    let r := prepare par T k w o (L.vertex α) y p q (L.past α) (L.past ω) guess
    let req := (prepareItem par I L α ω o y g nn m guess).out
    Data w r.out.table req.data 0 ∧ r.work ≤ prepCost par k w ∧
    ∀ (steps : Movement.Schedule V) (base : List V), Movement.Follows w steps req.layout →
      Forest.Flags w base req.asQuery.scheme.base →
      Queries.Valid w (r.out.packet (L.vertex α) y p α ω steps base) req := by
  obtain ⟨h,b⟩ := prepare_spec d u e v z l t o y nn m
  refine ⟨h.data,b,?_⟩
  intro steps base s a
  rw [prepared] at h s a ⊢
  exact h.packet rfl rfl rfl rfl rfl rfl (e.mono u.le) s a

theorem run_local (par : Parameters) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (T : Tables V) (I : Instance V)
      (k : Nat) (B g β : Rat) (p q : Fraction) (L : DP.Labels V) (i j : Nat)
      (o y : V) (nn : 0 ≤ β) (m : Nat) (a : Guess V),
      Data k T I B → Holds k p g → Holds k q β → Bounded par.M par.U a →
      (L.past i).length ≤ k → (L.past j).length ≤ k →
      let r := prepare par T k (needed par k) o (L.vertex i) y p q (L.past i) (L.past j) a
      Correct (needed par k) r.out (prepareItem par I L i j o y g nn m a).out ∧
        r.work ≤ C*(k+1)^d := by
  obtain ⟨C,d,b⟩ := prepCost_poly par Poly.input (needed_poly par Poly.input)
  refine ⟨C,d,?_⟩
  intro V inst T I k B g β p q L i j o y nn m a u e v z l t
  obtain ⟨h,w₀⟩ := prepare_spec u (enough (Nat.le_refl _)) e v z l t o y nn m
  exact ⟨h,Nat.le_trans w₀ (b k)⟩
end Geometry

end Orienteering.Binary
