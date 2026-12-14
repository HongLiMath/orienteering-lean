import Orienteering.BinaryFlowShrink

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

def tag (T : Tables V) (ts : List (Charge V)) (x : V) (out : Bool) : Discount.Port V :=
  match ts.find? (fun z => decide (x ∈ z.members)) with
  | none => (x,none)
  | some z => ((T.vertices.find? (fun v => decide (v ∈ z.members))).getD x,some out)

theorem tag_eq (u : Data k T I B) (a : Paired (Matches k b) ts ds) (x : V) (out : Bool) :
    tag T ts x out = Discount.tag I ds x out := by
  have q := paired_find (d:=fun z=>decide (x ∈ z.members)) (a:=fun s=>s.mask x)
    a (fun _ _ e=>flag_bit e.mask x)
  simp only [tag,Discount.tag,Discount.owner]
  cases t : ds.find? (fun s => s.mask x) with
  | none =>
    rw [t] at q
    rw [q.empty]
  | some s =>
    rw [t] at q
    obtain ⟨z,v,d⟩ := q.value
    simp only [v,Discount.representative,u.vertices,flag_bit d.mask]

def wiring (T : Tables V) (ts : List (Charge V)) (edges : E → V × V) (e : E) :=
  (tag T ts (edges e).1 true,tag T ts (edges e).2 false)

omit [DecidableEq E] in
theorem wiring_eq (u : Data k T I B) (a : Paired (Matches k b) ts ds) (edges : E → V × V) :
    wiring T ts edges = Discount.wiring I ds edges := by
  funext e
  simp only [wiring,Discount.wiring,tag_eq u a]

/-- Each tag inspects at most n blocks and then scans the vertices.
The endpoint map also applies at most n identifications along a cycle search. -/
def wireCost (k n : Nat) := (n+k+1)*(16*(k+1)*(k+1)+16)+n*(8*(k+1)+12)+8
end Rounding

end Flow

end Orienteering.Binary
