import Orienteering.BinaryResidualCost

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

def product (k n b c : Nat) (xs : Values E) (read : E → Eval Fraction) (e : E) :=
  let a := fetch k n xs e
  let y := read e
  let u := rmul (b+c+1) a.out y.out
  (⟨u.out,a.work+y.work+u.work+6⟩ : Eval _)

def productCost (k n b c j : Nat) := fetchCost k n+j+mulCost (b+c+1)+6

theorem Fits.dot (a : Fits k n b xs es weight) (l : es.length ≤ n)
    (r : ∀ e, Holds c (read e).out (f e) ∧ (read e).work ≤ j) :
    let w := (b+c+1)*n
    let z := total w (product k n b c xs read) es
    Holds w z.out (DP.total (fun e => weight e*f e) es) ∧
      z.work ≤ sumCost w n (productCost k n b c j) := by
  apply sum_on (b:=b+c) l
  intro e m
  obtain ⟨v,p⟩ := r e
  simp only [product,productCost]
  exact ⟨(a.atKey _ m).mul v (Nat.le_refl _),Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (fetch_work k a.short e) p) (rmul_work ..)) _⟩

def mass (k n b : Nat) (edges : E → V × V) (es : List E) (xs : Values E) (z : Charge V) :=
  total ((b+1)*n) (product k n b 0 xs (fun e => cross k z (edges e))) es

def massCost (k n b : Nat) := sumCost ((b+1)*n) n (productCost k n b 0 (crossCost k))

theorem Fits.mass_spec (a : Fits k n b xs es weight) (l : es.length ≤ n)
    (edges : E → V × V) (u : Matches k c z s) :
    Holds ((b+1)*n) (mass k n b edges es xs z).out (Discount.mass edges es weight s) ∧
    (mass k n b edges es xs z).work ≤ massCost k n b :=
  a.dot (f:=fun e=>Discount.crosses s (edges e)) (read:=fun e=>cross k z (edges e)) l
    (fun e => cross_spec u (edges e))
end Rounding

end Flow

end Orienteering.Binary
