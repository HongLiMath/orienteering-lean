import Orienteering.BinaryFindTwo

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

def move (k n b c w : Nat) (edges : E → V × V) (read : E → Eval Fraction)
    (cfg : Config V E) (ys : Values E) :=
  let t := pivot k n b c w edges read cfg.arcs cfg.active cfg.values ys
  (⟨{cfg with values := t.out},t.work+4⟩ : Eval _)

theorem Aligned.move_spec (a : Aligned k n b cfg state) (v : Weights n c state)
    (edges : E → V × V) (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j)
    (h : Fits k n (n*n) ys state.es d) :
    let y := move k n b c w edges read cfg ys
    Aligned k n b y.out (Discount.State.move edges f state d) ∧
      y.work ≤ pivotCost k n b c w j+4 := by
  obtain ⟨t,z⟩ := pivot_spec (a.values v) h v.size edges a.active a.count r
  simp only [move,a.arcs,Discount.State.move,Discount.cache_eq]
  exact ⟨⟨rfl,a.active,a.top,a.count,t.short,fun e m=>(t.atKey e m).rep⟩,
    Nat.add_le_add_right z _⟩

def circulate (T : Tables V) (k n b c w : Nat) (edges : E → V × V) (read : E → Eval Fraction)
    (cfg : Config V E) :=
  let z := direction k n c (wireCost k n) (wiring T cfg.top edges) cfg.arcs cfg.values
  match z.out with
  | none => (⟨none,z.work+4⟩ : Eval _)
  | some ys =>
    let r := move k n b c w edges read cfg ys
    ⟨some r.out,z.work+r.work+8⟩

def circulateCost (k n b c w j : Nat) :=
  directionCost k n c (wireCost k n)+(pivotCost k n b c w j+4)+8

theorem Aligned.circulate_spec (a : Aligned k n b cfg state) (v : Weights n c state)
    (u : Data k T I B) (edges : E → V × V)
    (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j) :
    let y := circulate T k n b c w edges read cfg
    Forest.Maybe (Aligned k n b) y.out
      ((Discount.direction (Discount.wiring I state.top edges) state.es state.w).map
        (Discount.State.move edges f state)) ∧ y.work ≤ circulateCost k n b c w j := by
  obtain ⟨t,z⟩ := (a.values v).direction_spec v.size (wireCost k n) (Discount.wiring I state.top edges)
  simp only [circulate,circulateCost,a.arcs,wiring_eq u a.top]
  cases eq : Discount.direction (Discount.wiring I state.top edges) state.es state.w with
  | none =>
    rw [eq] at t
    simp only [t.empty,Option.map_none]
    exact ⟨.none,by omega⟩
  | some d =>
    rw [eq] at t
    obtain ⟨ys,l,g⟩ := t.value
    obtain ⟨m,h⟩ := a.move_spec v edges r g
    simp only [l,Option.map_some]
    exact ⟨.some m,Nat.add_le_add_right (Nat.add_le_add z h) _⟩
end Rounding

end Flow

end Orienteering.Binary
