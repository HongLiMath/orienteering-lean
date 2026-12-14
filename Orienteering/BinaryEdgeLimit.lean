import Orienteering.BinarySignRate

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

structure Bound where
  room : Fraction
  slope : Fraction

structure Accurate (h : Nat) (u : Bound) (r : Discount.Limit) : Prop where
  room : Holds h u.room r.room
  slope : Holds h u.slope r.rate

def width (n c : Nat) := c+2+n*n+((c+1)*n+2)+(n*n+1)*n

def edgeLimit (k n c : Nat) (xs ys : Values E) (upper : Bool) (e : E) :=
  let u := fetch k n xs e
  let v := fetch k n ys e
  let z := rsub (c+1+1) (input 0 1) u.out
  (⟨if upper then Bound.mk z.out v.out else Bound.mk u.out (negative v.out),
    u.work+v.work+z.work+10⟩ : Eval _)

def edgeLimitCost (k n c : Nat) := fetchCost k n+fetchCost k n+(addCost (c+1+1)+2)+10

theorem edge_limits (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (u : Bool) :
    let t := visit (edgeLimit k n c xs ys u) es
    Paired (Accurate (width n c)) t.out (es.map (fun e =>
      if u then Discount.Limit.mk (1-weight e) (d e) else Discount.Limit.mk (weight e) (-d e))) ∧
      t.work ≤ visitCost n (edgeLimitCost k n c) := by
  constructor
  · apply visit_same
    intro e m
    have h := a.atKey e m
    have r := v.atKey e m
    have q : n*n ≤ width n c := by unfold width; omega
    cases u
    · exact ⟨h.mono (by unfold width;omega),⟨r.rep.neg,(r.size.neg).mono q⟩⟩
    · have z := (Holds.of_input (Size.one 0)).sub h (by omega : 0+c+1 ≤ c+1)
      exact ⟨z.mono (by unfold width;omega),r.mono q⟩
  · apply visit_work _ l
    intro e _
    simp only [edgeLimit,edgeLimitCost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (fetch_work k a.short e)
      (fetch_work k v.short e)) (rsub_work ..)) _
end Rounding

end Flow

end Orienteering.Binary
