import Orienteering.BinaryBlockRate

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

def rateWidth (n b w : Nat) := (n*n+w+1)*n+(b+(n*n+1)*n+1)*n+1

def rate (k n b c w : Nat) (edges : E → V × V) (read : E → Eval Fraction)
    (es : List E) (zs : List (Charge V)) (xs ys : Values E) :=
  let u := total ((n*n+w+1)*n) (product k n (n*n) w ys read) es
  let v := total ((b+(n*n+1)*n+1)*n) (rateTerm k n b c edges es xs ys) zs
  let r := radd (rateWidth n b w+1) u.out v.out
  (⟨r.out,u.work+v.work+r.work+8⟩ : Eval _)

def rateCost (k n b c w j : Nat) :=
  sumCost ((n*n+w+1)*n) n (productCost k n (n*n) w j)+
  sumCost ((b+(n*n+1)*n+1)*n) n (rateTermCost k n b c)+addCost (rateWidth n b w+1)+8

theorem rate_spec (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (edges : E → V × V) (u : Paired (Matches k b) zs bs)
    (h : bs.length ≤ n) (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j) :
    let y := rate k n b c w edges read es zs xs ys
    Holds (rateWidth n b w) y.out (Discount.rate edges f es bs weight d) ∧
      y.work ≤ rateCost k n b c w j := by
  obtain ⟨t,z⟩ := v.dot l r
  obtain ⟨x,y⟩ := sum_spec (read:=rateTerm k n b c edges es xs ys)
    (value:=fun s => if Discount.mass edges es weight s ≤ 2 then 0
      else s.weight * Discount.mass edges es d s)
    u (fun _ _ q => rate_term a v l edges q) h
  simp only [rate,Discount.rate,rateCost,rateWidth]
  exact ⟨t.add x (Nat.le_refl _),Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add z y) (radd_work ..)) _⟩
end Rounding

end Flow

end Orienteering.Binary
