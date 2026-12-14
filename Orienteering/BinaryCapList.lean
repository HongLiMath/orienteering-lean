import Orienteering.BinaryCapAt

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

variable {us₀ : List Bound} {rs : List Discount.Limit}

def cap (h : Nat) : List Bound → Eval (Option Fraction)
  | [] => ⟨none,1⟩
  | u::us =>
    let v := cap h us
    let y := capAt h u v.out
    ⟨y.out,v.work+y.work+4⟩

def capCost (h n : Nat) := n*(capAtCost h+4)+1

theorem cap_spec (d : Paired (Accurate h) us₀ rs) :
    Forest.Maybe (Holds (h+h)) (cap h us₀).out (Discount.Limit.cap rs) ∧
    (cap h us₀).work ≤ capCost h rs.length := by
  induction d with
  | nil => exact ⟨.none,by simp [cap,capCost]⟩
  | @cons u r us rs t _ ih =>
    obtain ⟨e,w⟩ := cap_at t ih.1
    refine ⟨e,?_⟩
    have a := ih.2
    simp only [cap,List.length_cons,capCost,Nat.succ_mul rs.length] at a ⊢
    omega

def step (h : Nat) (us : List Bound) :=
  let r := cap h us
  (⟨r.out.getD zero,r.work+4⟩ : Eval _)

theorem step_spec (d : Paired (Accurate h) us₀ rs) (l : rs.length ≤ n) :
    Holds (h+h) (step h us₀).out (Discount.Limit.step rs) ∧
    (step h us₀).work ≤ capCost h n+4 := by
  obtain ⟨e,w⟩ := cap_spec d
  refine ⟨?_,Nat.add_le_add_right (Nat.le_trans w
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)) 4⟩
  simp only [step,Discount.Limit.step]
  cases t : Discount.Limit.cap rs with
  | none =>
    rw [t] at e
    rw [e.empty]
    exact Holds.zero _
  | some x =>
    rw [t] at e
    obtain ⟨p,q,u⟩ := e.value
    rw [q]
    exact u
end Rounding

end Flow

end Orienteering.Binary
