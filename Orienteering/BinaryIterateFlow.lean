import Orienteering.BinaryNextFlow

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

def run (T : Tables V) (k n b c w : Nat) (edges : E → V × V)
    (read : E → Eval Fraction) (cfg : Config V E) : Nat → Eval (Config V E)
  | 0 => ⟨cfg,1⟩
  | t+1 =>
    let s := next T k n b c w edges read cfg
    match s.out with
    | none => ⟨cfg,s.work+4⟩
    | some q =>
      let z := run T k n b c w edges read q t
      ⟨z.out,s.work+z.work+6⟩

def runCost (k n b c w j t : Nat) := t*(nextCost k n b c w j+6)+1

theorem Aligned.run_spec (a : Aligned k n b cfg state) (v : Weights n i state)
    (u : Data k T I B) (edges : E → V × V)
    (r : ∀ e, Holds w (read e).out (f e) ∧ (read e).work ≤ j)
    (sz : state.top.length+t ≤ n) (le : i+t*stepBits n ≤ c) :
    let y := run T k n b c w edges read cfg t
    let z := Discount.State.run I edges f state t
    Aligned k n b y.out z ∧ Weights n c z ∧ z.top.length ≤ n ∧
      y.work ≤ runCost k n b c w j t := by
  induction t generalizing cfg state i with
  | zero =>
    exact ⟨a,v.mono (by omega),sz,by simp [runCost,run]⟩
  | succ t ih =>
    rw [Nat.succ_mul] at le
    have vc := v.mono (by omega : i ≤ c)
    obtain ⟨d,g⟩ := a.next_spec vc u edges r
    simp only [run,Discount.State.run,runCost,Nat.succ_mul t]
    cases eq : Discount.State.next I edges f state with
    | none =>
      rw [eq] at d
      simp only [d.empty]
      exact ⟨a,vc,by omega,by omega⟩
    | some s =>
      rw [eq] at d
      obtain ⟨q,y,p⟩ := d.value
      have := top_step eq
      obtain ⟨e,l,x,m⟩ := ih p (v.next eq) (by omega) (by omega)
      simp only [y]
      unfold runCost at m
      exact ⟨e,l,x,by omega⟩
end Rounding

end Flow

end Orienteering.Binary
