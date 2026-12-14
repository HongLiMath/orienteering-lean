import Orienteering.BinaryIntegralPoly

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
variable {ds : List (Discount.Block V)} {ts : List (Charge V)}
    {state : Discount.State V E} {x₀ : V}
variable {cfg cfg' : Config V E} {post : Discount.State V E}
open Growth.Param
variable {tree : Wood V} {x₁ y₁ : V} {ps qs arcs links : List (V × V)}
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Discount (iterations)
open Discount.Recovery.Fraction (count)

def unitWeight (h t : Nat) := rdiv (h+1) (input 0 1) (input h t)

theorem unit_spec (e : t ≤ h) :
    Holds h (unitWeight h t).out (Discount.amount t) ∧ (unitWeight h t).work ≤ cost (h+1) := by
  have s := (Holds.of_input (Size.one 0)).div (Holds.of_input (Size.index e))
    (by omega : 0+h ≤ h)
  exact ⟨s.mono (by omega),Op.work .div (h+1) (input 0 1) (input h t)⟩

def integerArcs (T : Tables V) (Y : TablesForFlow V) (k b m n l j : Nat)
    (links arcs qs : List (V × V)) :=
  let N := Evaluation.roundingRoom n l j m
  let h := count n l j
  let u := unitWeight h (iterations qs n j)
  let z := integral T k N b h (residualBits m b) links Prod.fst
    (fun e : Discount.Key V => residual Y k b m e.1) arcs.zipIdx Y.blocks u.out
  (⟨z.out,z.work+u.work+countCost n l j+unaryCost h+8*(N+1)⟩ : Eval _)

def integerCost (k b m n l j : Nat) :=
  let N := Evaluation.roundingRoom n l j m
  let h := count n l j
  integralCost k N b h (residualBits m b) (residualCost k b m)+
    cost (h+1)+countCost n l j+unaryCost h+8*(N+1)

theorem integer_spec (u : Data k T I B) (a : Prepared k b m Y fare bs)
    (tr : tree.links.length ≤ 3*n) (len : qs.length ≤ l)
    (e : arcs = (Evaluation.fractionalRun I fare i m bs qs n j).out)
    (sz : arcs.length ≤ Evaluation.responseSize n l j) :
    let z := integerArcs T Y k b m n l j tree.links arcs qs
    let N := Evaluation.roundingRoom n l j m
    z.out = (Evaluation.integerArcs I tree fare bs qs n l j i m).out ∧
      z.work ≤ integerCost k b m n l j ∧ z.out.length ≤ N+N*k := by
  let N := Evaluation.roundingRoom n l j m
  have tl : tree.links.length ≤ N := by unfold N Evaluation.roundingRoom; omega
  have fuel : 2*(bs.length+arcs.zipIdx.length)+1 ≤ N := by
    have := a.count
    rw [List.length_zipIdx]
    unfold N Evaluation.roundingRoom; omega
  obtain ⟨t,g⟩ := unit_spec (iteration_le len n j)
  obtain ⟨p,v,y⟩ := integral_spec (fare:=Discount.residual fare bs)
    (read:=fun e : Discount.Key V => residual Y k b m e.1)
    u t tl a.blocks fuel Prod.fst (fun e => residual_spec a e.1)
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add v g) _) _) _,y⟩
  simp only [integerArcs,Evaluation.integerArcs,Discount.Recovery.Rounding.round_eq]
  unfold N at p
  rw [p,e]
end Rounding

end Flow

end Orienteering.Binary
