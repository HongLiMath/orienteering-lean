import Orienteering.BinaryArcUpdate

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

def pivot (k n b c w : Nat) (edges : E → V × V) (read : E → Eval Fraction)
    (es : List E) (zs : List (Charge V)) (xs ys : Values E) :=
  let t := sign k n b c w edges read es zs xs ys
  let a := limits k n c edges es zs xs t.out
  let h := width n c
  let s := step h a.out
  let r := visit (keyed (push k n c (h+h) xs t.out s.out)) es
  (⟨r.out,t.work+a.work+s.work+r.work+12⟩ : Eval _)

def pivotCost (k n b c w j : Nat) :=
  let h := width n c
  signCost k n b c w j+limitsCost k n c+(capCost h (3*n)+4)+visitCost n (pushCost k n c (h+h)+2)+12

def pivotWidth (n c : Nat) := c+(width n c+width n c+n*n)+1

theorem pivot_spec (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (edges : E → V × V) (u : Paired (Matches k b) zs bs)
    (h : bs.length ≤ n) (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j) :
    let y := pivot k n b c w edges read es zs xs ys
    Fits k n (pivotWidth n c) y.out es (Discount.pivot edges f es bs weight d) ∧
      y.work ≤ pivotCost k n b c w j := by
  obtain ⟨x,y⟩ := sign_spec a v l edges u h r
  obtain ⟨p,q,m⟩ := limits_spec a x l edges u h
  obtain ⟨z,t⟩ := step_spec p m
  obtain ⟨o,e⟩ := update a x l z
  simp only [pivot,pivotCost,Discount.pivot,pivotWidth]
  exact ⟨o,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add y q) t) e) _⟩
end Rounding

end Flow

end Orienteering.Binary
