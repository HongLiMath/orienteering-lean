import Orienteering.RecoveryInteger

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Integral
open Recovery.Rounding Wood.Measure

def width (k h n : Nat) :=
  n+3*n+(2*(Flow.capacity n+Paths.rawCost k h n)+1)

def query (n : Nat) :=
  Flow.query n + spanWork (Flow.capacity n) (2*Flow.query n+20)+12

def convert (k : Nat) (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (g : Growth.Record V) :=
  let bs := Zone.pool J Z g.periods ds
  let n := J.vertices.length
  let L := Zone.limit ds.length n h (cap J x) bs
  let tree : Wood V := ⟨g.last.rep,Growth.edges g⟩
  let es := (Flow.beginRow J x Z ds h g).out
  roundFlow (width k h n) (query n) J tree (residual (Zone.charged J Z L) bs)
    Prod.fst es.zipIdx bs (Discount.amount (iterations ds n h))

theorem convert_eq (k : Nat) (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (g : Growth.Record V) :
    (convert k J x Z ds h g).out = Paths.rounded J x Z ds h g := by
  simp only [convert,round_eq,Paths.rounded,Flow.beginRow,Recovery.Fraction.compute_eq,Discount.flow]

theorem initial_size (J : Instance V) (x : V) (Z : Zone V) (h : Nat)
    (g : Growth.Record V) (len : ds.length ≤ 2*k+1) :
    (Flow.beginRow J x Z ds h g).out.zipIdx.length ≤ Paths.rawCost k h J.vertices.length := by
  simp only [Flow.beginRow,Recovery.Fraction.compute_eq,List.length_zipIdx]
  have scaled := Nat.mul_le_mul_right (J.vertices.length+1) len
  have w := Nat.add_le_add_right scaled 2
  have it := Nat.mul_le_mul_left h (Nat.mul_le_mul_left h (Nat.mul_le_mul w w))
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul it scaled) (Nat.le_add_right ..))
  exact rounds_size J _ ds _ _ _ _

end Integral
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
