import Orienteering.BinaryArcMass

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

def atTwo (w : Nat) (p : Fraction) := atMost (w+1+1) p (input 1 2)

theorem at_two (u : Holds w p x) : (atTwo w p).out = true ↔ x ≤ 2 :=
  (u.mono (Nat.le_succ _)).le ((Holds.of_input Size.two).mono (Nat.le_add_left _ _))

def rateTerm (k n b c : Nat) (edges : E → V × V) (es : List E)
    (xs ys : Values E) (z : Charge V) :=
  let a := mass k n c edges es xs z
  let d := mass k n (n*n) edges es ys z
  let v := atTwo ((c+1)*n) a.out
  let t := rmul (b+(n*n+1)*n+1) z.weight d.out
  (⟨if v.out then zero else t.out,a.work+d.work+v.work+t.work+10⟩ : Eval _)

def rateTermCost (k n b c : Nat) :=
  massCost k n c+massCost k n (n*n)+(lessCost ((c+1)*n+1+1)+2)+mulCost (b+(n*n+1)*n+1)+10

theorem rate_term (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (edges : E → V × V) (u : Matches k b z s) :
    let y := rateTerm k n b c edges es xs ys z
    Holds (b+(n*n+1)*n) y.out (if Discount.mass edges es weight s ≤ 2 then 0
      else s.weight * Discount.mass edges es d s) ∧ y.work ≤ rateTermCost k n b c := by
  obtain ⟨x,f⟩ := a.mass_spec l edges u
  obtain ⟨q,g⟩ := v.mass_spec l edges u
  simp only [rateTerm,at_two x]
  constructor
  · split
    · exact Holds.zero _
    · exact u.weight.mul q (Nat.le_refl _)
  · simp only [atTwo,atMost,less_work,rateTermCost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add f g) _) (rmul_work ..)) _
end Rounding

end Flow

end Orienteering.Binary
