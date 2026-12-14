import Orienteering.BinaryCirculate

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

def next (T : Tables V) (k n b c w : Nat) (edges : E → V × V)
    (read : E → Eval Fraction) (cfg : Config V E) :=
  let s := find (hitTwo k n c edges cfg.arcs cfg.values) cfg.active
  match s.out with
  | some z => (⟨some (shrink T edges cfg z),s.work+shrinkCost k n+6⟩ : Eval _)
  | none =>
    let t := circulate T k n b c w edges read cfg
    ⟨t.out,s.work+t.work+6⟩

def nextCost (k n b c w j : Nat) :=
  findCost n (hitCost k n c)+shrinkCost k n+circulateCost k n b c w j+6

theorem Aligned.next_spec (a : Aligned k n b cfg state) (v : Weights n c state)
    (u : Data k T I B) (edges : E → V × V)
    (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j) :
    let y := next T k n b c w edges read cfg
    Forest.Maybe (Aligned k n b) y.out (Discount.State.next I edges f state) ∧
    y.work ≤ nextCost k n b c w j := by
  obtain ⟨d,g⟩ := find_spec (a.values v) v.size edges a.active
  have z := Nat.le_trans g (Nat.add_le_add_right (Nat.mul_le_mul_right _ a.count) 1)
  simp only [next,a.arcs,nextCost,Discount.State.next,Discount.State.threshold]
  cases eq : state.bs.find? (fun s=>decide (Discount.mass edges state.es state.w s = 2)) with
  | none =>
    rw [eq] at d
    obtain ⟨e,t⟩ := a.circulate_spec v u edges r
    simp only [d.empty]
    exact ⟨e,Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans z (Nat.le_add_right ..)) t) _⟩
  | some s =>
    rw [eq] at d
    obtain ⟨q,y,t⟩ := d.value
    simp only [y]
    exact ⟨.some (a.shrink_spec u edges t),
      Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right z _) (Nat.le_add_right ..)) _⟩
end Rounding

end Flow

end Orienteering.Binary
