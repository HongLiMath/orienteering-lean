import Orienteering.BinaryPriceRate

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

def flipValue (k n : Nat) (ys : Values E) (e : E) :=
  let y := fetch k n ys e
  (⟨negative y.out,y.work+4⟩ : Eval _)

theorem Fits.negate (v : Fits k n b ys es d) (l : es.length ≤ n) :
    let z := visit (keyed (flipValue k n ys)) es
    Fits k n b z.out es (Discount.reverseRate d) ∧
      z.work ≤ visitCost n (fetchCost k n+4+2) := by
  apply materialize l
  intro e m
  have h := v.atKey e m
  exact ⟨⟨h.rep.neg,h.size.neg⟩,Nat.add_le_add_right (fetch_work k v.short e) _⟩

def sign (k n b c w : Nat) (edges : E → V × V) (read : E → Eval Fraction)
    (es : List E) (zs : List (Charge V)) (xs ys : Values E) :=
  let t := rate k n b c w edges read es zs xs ys
  let a := atMost (rateWidth n b w+1) t.out zero
  let h := visit (keyed (flipValue k n ys)) es
  (⟨if a.out then ys else h.out,t.work+a.work+h.work+8⟩ : Eval _)

def signCost (k n b c w j : Nat) :=
  rateCost k n b c w j+(lessCost (rateWidth n b w+1)+2)+visitCost n (fetchCost k n+4+2)+8

theorem sign_spec (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (edges : E → V × V) (u : Paired (Matches k b) zs bs)
    (h : bs.length ≤ n) (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j) :
    let y := sign k n b c w edges read es zs xs ys
    Fits k n (n*n) y.out es (Discount.signed edges f es bs weight d) ∧
      y.work ≤ signCost k n b c w j := by
  obtain ⟨x,y⟩ := rate_spec a v l edges u h r
  obtain ⟨t,z⟩ := v.negate l
  simp only [sign,Discount.signed,x.le (Holds.zero _)]
  constructor
  · split
    · exact v
    · exact t
  · simp only [atMost,less_work,signCost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right y _) z) _
end Rounding

end Flow

end Orienteering.Binary
