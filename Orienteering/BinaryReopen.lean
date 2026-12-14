import Orienteering.BinaryToward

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

def visits (z : Charge V) (out : Bool) (arcs : List (V × V)) :=
  (arcs.map (Discount.endOf out)).filter (fun x => decide (x ∈ z.members))

theorem visits_eq (e : Matches k b z s) (out : Bool) (arcs : List (V × V)) :
    visits z out arcs = Discount.visits s out arcs := by
  simp only [visits,Discount.visits,flag_bit e.mask]

def inspectCost (k m : Nat) := m*(8*(k+1)*(k+1)+24)+20

def reopen (T : Tables V) (k n : Nat) (links arcs : List (V × V)) :
    List (Charge V) → Eval (List (V × V))
  | [] => ⟨arcs,1⟩
  | z::ts =>
    let r := inspectCost k arcs.length
    match visits z false arcs, visits z true arcs with
    | [x],[y] =>
      let path := follow T links x y T.vertices.length
      let a := reopen T k n links (arcs++path) ts
      ⟨a.out,r+followCost k n+a.work⟩
    | _,_ => ⟨arcs,r+1⟩

theorem reopen_eq (u : Data k T I B) (a : Paired (Matches k b) ts ds)
    (n : Nat) (tree : Wood V) (arcs : List (V × V)) :
    (reopen T k n tree.links arcs ts).out = Discount.reopen I tree arcs ds := by
  induction a generalizing arcs with
  | nil => rfl
  | cons e _ ih =>
    rw [reopen,Discount.reopen]
    simp only [u.vertices,visits_eq e,follow_eq u,ih,Discount.joinPath]
    split <;> simp_all
end Rounding

end Flow

end Orienteering.Binary
