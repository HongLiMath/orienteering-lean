import Orienteering.BinaryReopenWork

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
variable {ds : List (Discount.Block V)} {ts : List (Charge V)}
    {state : Discount.State V E} {x₀ : V}
variable {cfg cfg' : Config V E} {post : Discount.State V E}
open Growth.Param
variable {tree : Wood V} {x₁ y₁ : V} {ps qs arcs links : List (V × V)}

def beginFlow (es : List E) (zs : List (Charge V)) (p : Fraction) : Config V E :=
  ⟨es,zs,[],es.map fun e => (e,p)⟩

omit [DecidableEq V] in
theorem begin_spec (s : Holds c p x) (e : es.length ≤ n)
    (d : Paired (Matches k b) zs bs) (a : bs.length ≤ n) :
    let z : Discount.State V E := ⟨es,bs,[],fun _=>x⟩
    Aligned k n b (beginFlow es zs p) z ∧ Weights n c z := by
  have v := constant_table s e k
  exact ⟨⟨rfl,d,.nil,a,v.short,fun e m => (v.atKey e m).rep⟩,uniform_weights x s.size e bs⟩

def finalWidth (n c : Nat) := c+n*stepBits n

def integral (T : Tables V) (k n b c w : Nat) (links : List (V × V))
    (edges : E → V × V) (read : E → Eval Fraction) (es : List E) (zs : List (Charge V))
    (p : Fraction) :=
  let d := finalWidth n c
  let t := 2*(zs.length+es.length)+1
  let y := run T k n b d w edges read (beginFlow es zs p) t
  let z := result T k n d links edges y.out
  (⟨z.out,y.work+z.work+12*(n+1)⟩ : Eval _)

def integralCost (k n b c w j : Nat) :=
  let d := finalWidth n c
  runCost k n b d w j n+resultCost k n d+12*(n+1)

theorem integral_spec (a : Data k T I B) (s : Holds c p x)
    (l : tree.links.length ≤ n) (d : Paired (Matches k b) zs bs)
    (fuel : 2*(bs.length+es.length)+1 ≤ n) (edges : E → V × V)
    (r : ∀ e, Holds w (read e).out (fare (edges e)) ∧ (read e).work ≤ j) :
    let z := integral T k n b c w tree.links edges read es zs p
    z.out = Discount.integralize I tree fare edges es bs (fun _=>x) ∧
    z.work ≤ integralCost k n b c w j ∧ z.out.length ≤ n+n*k := by
  obtain ⟨h,v⟩ := begin_spec (es:=es) s (by omega : es.length ≤ n) d (by omega)
  obtain ⟨t,e,u,q⟩ := h.run_spec (t:=2*(bs.length+es.length)+1) v a edges r (by simpa using fuel)
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stepBits n) fuel) c)
  obtain ⟨g,y,i⟩ := t.result_spec e a l u edges
  have z := Nat.le_trans q (Nat.add_le_add_right (Nat.mul_le_mul_right _ fuel) 1)
  simp only [integral,integralCost,Discount.integralize,d.length,finalWidth]
  exact ⟨g,Nat.add_le_add_right (Nat.add_le_add z y) _,i⟩
end Rounding

end Flow

end Orienteering.Binary
