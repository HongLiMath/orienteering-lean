import Orienteering.BinaryDivergence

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

/-- h pays for a call to the current endpoint map, including every
identification on the way down. The list stores the lifted values once. -/
def cycle (k n h : Nat) (ends : E → W × W) : List E → Eval (Option (Values E))
  | [] => ⟨none,1⟩
  | a::es =>
    let u := ends a
    if u.1 = u.2 then ⟨some [(a,input 0 1)],h+8*(k+1)+8⟩ else
    let r := cycle k n h (Discount.contract ends u.1 u.2) es
    match r.out with
    | none => ⟨none,r.work+h+8*(k+1)+8⟩
    | some xs =>
      let t := net k n h ends u.2 xs es
      ⟨some ((a,t.out)::xs),r.work+t.work+h+8*(k+1)+12⟩

def cycleCost (k n h m : Nat) := m*(netCost k n h+h+8*(k+1)+12)+1

def Lift (k n m : Nat) (xs : Values E) (d : E → Rat) :=
  Encodes k n xs d ∧ xs.length ≤ m

theorem cycle_spec (k n h : Nat) (ends : E → W × W) (m : es.length ≤ n) :
    Forest.Maybe (Lift k n es.length) (cycle k n h ends es).out (Discount.cycle ends es) ∧
    (cycle k n h ends es).work ≤ cycleCost k n h es.length := by
  induction es generalizing ends with
  | nil => exact ⟨.none,by simp [cycle,cycleCost]⟩
  | cons a es ih =>
    have l := Nat.le_of_succ_le m
    simp only [cycle,Discount.cycle,List.length_cons,cycleCost,Nat.succ_mul es.length]
    split
    · have u := (Encodes.empty (E := E) k n).cons a (Holds.of_input (Size.one 0)).rep
      exact ⟨.some ⟨u,Nat.succ_le_succ (Nat.zero_le _)⟩,by simp only; omega⟩
    · obtain ⟨u,w⟩ := ih (Discount.contract ends (ends a).1 (ends a).2) l
      unfold cycleCost at w
      cases c : Discount.cycle (Discount.contract ends (ends a).1 (ends a).2) es with
      | none =>
        rw [c] at u
        simp only [u.empty,Option.map_none]
        exact ⟨.none,by omega⟩
      | some d =>
        rw [c] at u
        obtain ⟨ys,eq,v,len⟩ := u.value
        have sc (e : E) := (cycle_bound c e).mono (Nat.mul_le_mul l l)
        obtain ⟨d₀,pay⟩ := net_spec v (Nat.le_trans len l) sc l h ends (ends a).2
        simp only [eq,Option.map_some]
        exact ⟨.some ⟨v.cons a d₀,Nat.succ_le_succ len⟩,by omega⟩

end Rounding

end Flow

end Orienteering.Binary
