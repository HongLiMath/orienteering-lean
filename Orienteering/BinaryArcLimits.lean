import Orienteering.BinaryBlockLimit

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

def limits (k n c : Nat) (edges : E → V × V) (es : List E) (zs : List (Charge V))
    (xs ys : Values E) :=
  let a := visit (edgeLimit k n c xs ys false) es
  let d := visit (edgeLimit k n c xs ys true) es
  let v := visit (blockLimit k n c edges es xs ys) zs
  (⟨a.out++d.out++v.out,a.work+d.work+v.work+12*(es.length+1)⟩ : Eval _)

def limitsCost (k n c : Nat) :=
  let u := visitCost n (edgeLimitCost k n c)
  u+u+visitCost n (blockLimitCost k n c)+12*(n+1)

theorem limits_spec (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (edges : E → V × V) (u : Paired (Matches k b) zs bs)
    (h : bs.length ≤ n) :
    let t := limits k n c edges es zs xs ys
    let rs := Discount.limits edges es bs weight d
    Paired (Accurate (width n c)) t.out rs ∧ t.work ≤ limitsCost k n c ∧ rs.length ≤ 3*n := by
  obtain ⟨p,y⟩ := edge_limits a v l false
  obtain ⟨q,w⟩ := edge_limits a v l true
  obtain ⟨r,z⟩ := visit_spec (Q:=Accurate (width n c)) (f:=blockLimit k n c edges es xs ys)
    (g:=Discount.limitBlock edges es weight d) u (fun _ _ t=>block_limit a v l edges t) h
  simp only [limits,limitsCost,Discount.limits,List.length_append,List.length_map]
  exact ⟨(p.append q).append r,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add y w) z)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ l)),by omega⟩
end Rounding

end Flow

end Orienteering.Binary
