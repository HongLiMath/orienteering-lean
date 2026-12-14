import Orienteering.BinaryEdgeLimit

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

def blockLimit (k n c : Nat) (edges : E → V × V) (es : List E) (xs ys : Values E) (z : Charge V) :=
  let a := mass k n c edges es xs z
  let d := mass k n (n*n) edges es ys z
  let v := atTwo ((c+1)*n) a.out
  let p := rsub ((c+1)*n+2+1) (input 1 2) a.out
  let q := rsub ((c+1)*n+2+1) a.out (input 1 2)
  (⟨if v.out then Bound.mk p.out d.out else Bound.mk q.out (negative d.out),
    a.work+d.work+v.work+p.work+q.work+14⟩ : Eval _)

def blockLimitCost (k n c : Nat) :=
  let u := addCost ((c+1)*n+2+1)+2
  massCost k n c+massCost k n (n*n)+(lessCost ((c+1)*n+1+1)+2)+u+u+14

theorem block_limit (a : Fits k n c xs es weight) (v : Fits k n (n*n) ys es d)
    (l : es.length ≤ n) (edges : E → V × V) (u : Matches k b z s) :
    let t := blockLimit k n c edges es xs ys z
    Accurate (width n c) t.out (Discount.limitBlock edges es weight d s) ∧
      t.work ≤ blockLimitCost k n c := by
  obtain ⟨x,f⟩ := a.mass_spec l edges u
  obtain ⟨q,g⟩ := v.mass_spec l edges u
  have r : (n*n+1)*n ≤ width n c := Nat.le_add_left ..
  have two := Holds.of_input Size.two
  simp only [blockLimit,Discount.limitBlock,at_two x]
  constructor
  · split
    · have z := two.sub x (by omega : 1+(c+1)*n+1 ≤ (c+1)*n+2)
      exact ⟨z.mono (by unfold width;omega),q.mono r⟩
    · have rem₀ := x.sub two (by omega : (c+1)*n+1+1 ≤ (c+1)*n+2)
      have d₀ : Holds (width n c) (negative (mass k n (n*n) edges es ys z).out)
          (-Discount.mass edges es d s) := ⟨q.rep.neg,q.size.neg.mono r⟩
      exact ⟨rem₀.mono (by unfold width;omega),d₀⟩
  · simp only [atTwo,atMost,less_work,blockLimitCost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add f g) _) (rsub_work ..)) (rsub_work ..)) _
end Rounding

end Flow

end Orienteering.Binary
