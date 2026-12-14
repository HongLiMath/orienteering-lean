import Orienteering.BinaryDirection

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}
variable {edges : E → V × V} {Y : TablesForFlow V} {fare : V × V → Rat}
    {weight : E → Rat}

def discount (k b : Nat) (a : V × V) (z : Charge V) :=
  let u := cross k z a
  let r := rmul (b+1) z.weight u.out
  (⟨r.out,u.work+r.work+4⟩ : Eval _)

def discountCost (k b : Nat) := crossCost k+mulCost (b+1)+4

theorem discount_spec (a : V × V) (u : Matches k b z s) :
    Holds b (discount k b a z).out (s.weight * Discount.crosses s a) ∧
    (discount k b a z).work ≤ discountCost k b := by
  obtain ⟨t,d⟩ := cross_spec u a
  exact ⟨u.weight.mul t (Nat.le_refl _),Nat.add_le_add_right (Nat.add_le_add d (rmul_work ..)) _⟩

def residual (Y : TablesForFlow V) (k b m : Nat) (a : V × V) :=
  let p := lookup k a Y.fees.costs
  let u := total ((b+1)*m) (discount k b a) Y.blocks
  let r := rsub (residualBits m b+1) p.out u.out
  (⟨r.out,p.work+u.work+r.work+6⟩ : Eval _)

def residualCost (k b m : Nat) :=
  readCost k+sumCost ((b+1)*m) m (discountCost k b)+(addCost (residualBits m b+1)+2)+6

theorem residual_spec (a : Prepared k b m Y fare bs) (e : V × V) :
    Holds (residualBits m b) (residual Y k b m e).out (Discount.residual fare bs e) ∧
    (residual Y k b m e).work ≤ residualCost k b m := by
  obtain ⟨t,d⟩ := sum_spec (read:=discount k b e)
    (value:=fun s => s.weight * Discount.crosses s e)
    a.blocks (fun _ _ h => discount_spec e h) a.count
  simp only [residual,residualCost,Discount.residual,residualBits]
  exact ⟨(a.edges.holds e).sub t (Nat.le_refl _),Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (a.edges.get e) d) (rsub_work ..)) _⟩
end Rounding

end Flow

end Orienteering.Binary
