import Orienteering.BinaryBid

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


variable {X U W : Type} {P : U → W → Prop} {xs : List X}
    {f : X → Eval (Option U)} {g : X → Option W}

def gatherSome (f : X → Eval (Option U)) : List X → Eval (List U)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := f x
    let v := gatherSome f xs
    ⟨match a.out with | none => v.out | some y => y::v.out,a.work+v.work+4⟩

theorem gather_some (h : ∀ x, Maybe P (f x).out (g x)) (xs : List X) :
    Paired P (gatherSome f xs).out (xs.filterMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [gatherSome,List.filterMap_cons]
    have a := h x
    generalize (f x).out = u at a ⊢
    generalize g x = v at a ⊢
    cases a with
    | none => exact ih
    | some z => exact .cons z ih

theorem gather_work (l : xs.length ≤ k) (h : ∀ x, (f x).work ≤ m) :
    (gatherSome f xs).work ≤ visitCost k m := by
  have a : (gatherSome f xs).work ≤ visitCost xs.length m := by
    clear l
    induction xs with
    | nil => simp [gatherSome,visitCost]
    | cons x xs ih =>
      have w := h x
      simp only [gatherSome,visitCost,List.length_cons,Nat.succ_mul xs.length]
      unfold visitCost at ih
      omega
  exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

end Forest

end Orienteering.Binary
