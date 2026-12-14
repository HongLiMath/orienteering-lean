import Orienteering.BinaryClockExecute

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}

open Growth.Param (Cursor Term)
variable {c₀ : Cursor V}

variable {z : Clock V}

def read (e : Param.Test V) (r : Snapshot V) : Bool :=
  match e with
  | .linked x y => decide ((r.atV x).rep = (r.atV y).rep)
  | .active x => decide (r.active x)

theorem View.read_eq (v : View I r s) (e : Param.Test V) :
    read e r = Param.read e s := by
  cases e <;> simp only [read,Param.read,(v.cell _).rep,v.active]

def ask (T : Tables V) (k b j : Nat) (flags : List V)
    (q : Fraction) (e : Param.Test V) (p : Fraction) :=
  let a := execute T k b j (3*k) flags q (3*T.vertices.length) p
  (⟨read e a.out.state,a.work+4*scan k a.out.state+12*(k+1)⟩ : Eval _)

def askCost (k b j : Nat) :=
  executeCost k b j (3*k)+4*scanCost k (capacity k b j (3*k))+12*(k+1)

theorem ask_spec (h : Data k T I B) (a : Flags k flags A) (tc : Holds b q t)
    (e : Param.Test V) (hp : Holds j p x) :
    (ask T k b j flags q e p).out = Param.ask I A t e x ∧
    (ask T k b j flags q e p).work ≤ askCost k b j := by
  obtain ⟨f,d⟩ := execute_spec h a tc hp (Nat.mul_le_mul_left 3 h.size)
  simp only [ask,h.vertices,Param.read_execute]
  exact ⟨f.state.read_eq e,Nat.add_le_add_right
    (Nat.add_le_add d (Nat.mul_le_mul_left 4 (f.state.scan_work h f.bound))) _⟩

end Forest

end Orienteering.Binary
