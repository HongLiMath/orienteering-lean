import Orienteering.BinaryArcLimits
import Orienteering.BinaryCapList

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

def push (k n c h : Nat) (xs ys : Values E) (t : Fraction) (e : E) :=
  let u := fetch k n xs e
  let d := fetch k n ys e
  let a := rmul (h+n*n+1) t d.out
  let r := radd (c+(h+n*n)+1+1) u.out a.out
  (⟨r.out,u.work+d.work+a.work+r.work+10⟩ : Eval _)

def pushCost (k n c h : Nat) :=
  fetchCost k n+fetchCost k n+mulCost (h+n*n+1)+addCost (c+(h+n*n)+1+1)+10

theorem update (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (t : Holds h p x) :
    let r := visit (keyed (push k n c h xs ys p)) es
    Fits k n (c+(h+n*n)+1) r.out es (Discount.advance weight d x) ∧
      r.work ≤ visitCost n (pushCost k n c h+2) := by
  apply materialize l
  intro e m
  have z := t.mul (v.atKey _ m) (Nat.le_refl _)
  simp only [push,pushCost,Discount.advance]
  exact ⟨(a.atKey e m).add z (Nat.le_refl _),Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (fetch_work k a.short e)
    (fetch_work k v.short e)) (rmul_work ..)) (radd_work ..)) _⟩
end Rounding

end Flow

end Orienteering.Binary
