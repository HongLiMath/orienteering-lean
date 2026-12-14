import Orienteering.BinaryWoodColumn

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

def ahead (T : Tables V) (links : List (V × V)) (x y : V) (e : V × V) :=
  let ps := links.filter (fun a=>decide (a.1 ≠ e.2 ∧ a.2 ≠ e.2))
  let t := scanLinks T (Wood.empty V) ps
  decide (e.1 = x) && !(decide (t.name y = t.name e.1))

def toward (T : Tables V) (links : List (V × V)) (x y : V) :=
  (links ++ links.map Prod.swap).find? (ahead T links x y)

theorem toward_eq (u : Data k T I B) (tree : Wood V) (x y : V) :
    toward T tree.links x y = Discount.toward I tree x y := by
  have eq : ahead T tree.links x y = Discount.ahead I tree x y := by
    funext e
    simp only [ahead,Discount.ahead,Wood.paint,Wood.eraseVertex,scan_eq u]
  simp only [toward,eq,Discount.toward,Wood.oriented]

def towardCost (k n : Nat) :=
  (n+n)*(scanCost k n+12*(n+1)*(k+1)+8*(k+1)*(k+1)+16)+8*(n+1)

def follow (T : Tables V) (links : List (V × V)) (x y : V) : Nat → List (V × V)
  | 0 => []
  | t+1 =>
    if x = y then [] else
    match toward T links x y with
    | none => []
    | some a => a::follow T links a.2 y t

theorem follow_eq (u : Data k T I B) (tree : Wood V) (x y : V) (m : Nat) :
    follow T tree.links x y m = Discount.follow I tree x y m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [follow,Discount.follow,toward_eq u]
    split
    · rfl
    cases Discount.toward I tree x y <;> simp [ih]

theorem follow_len (T : Tables V) (links : List (V × V)) (x y : V) (m : Nat) :
    (follow T links x y m).length ≤ m := by
  induction m generalizing x with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [follow]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

def followCost (k n : Nat) := k*(towardCost k n+4*(k+1)+8)+1
end Rounding

end Flow

end Orienteering.Binary
