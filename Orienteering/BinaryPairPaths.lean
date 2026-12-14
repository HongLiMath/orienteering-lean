import Orienteering.BinaryIntegerArcs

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

/-- Pairing uses only list operations and comparisons of vertex names.
Each charged step can inspect at most a pair of names. -/
def pair (T : Tables V) (Y : TablesForFlow V) (k b m n l j : Nat)
    (links arcs qs : List (V × V)) :=
  let a := integerArcs T Y k b m n l j links arcs qs
  let x := Discount.Recovery.Pairing.pair a.out qs
  (⟨x.out,a.work+4*(k+1)*x.work+6⟩ : Eval _)

def pairCost (k b m n l j : Nat) :=
  let N := Evaluation.roundingRoom n l j m
  integerCost k b m n l j+4*(k+1)*Discount.Recovery.Pairing.cost (N+N*k) l+6

theorem pair_spec (u : Data k T I B) (a : Prepared k b m Y fare bs)
    (tr : tree.links.length ≤ 3*n) (len : qs.length ≤ l)
    (e : arcs = (Evaluation.fractionalRun I fare i m bs qs n j).out)
    (sz : arcs.length ≤ Evaluation.responseSize n l j) :
    let z := pair T Y k b m n l j tree.links arcs qs
    z.out = (Evaluation.paired I tree fare bs qs n l j i m).out ∧
      z.work ≤ pairCost k b m n l j := by
  obtain ⟨eq,v,h⟩ := integer_spec u a tr len e sz
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add v
    (Nat.mul_le_mul_left _ (Discount.Recovery.Pairing.pair_le len h))) _⟩
  simp only [pair,Evaluation.paired,eq]

open Poly

theorem round_room_poly {n l j m : Nat → Nat}
    (a : Poly n) (s : Poly l) (d : Poly j) (p : Poly m) :
    Poly fun i => Evaluation.roundingRoom (n i) (l i) (j i) (m i) :=
  (((constant 3).times a).plus ((constant 2).times
    (p.plus (Evaluation.response_poly a s d)))).plus (constant 1)
end Rounding

end Flow

end Orienteering.Binary
