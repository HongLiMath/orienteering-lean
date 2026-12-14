import Orienteering.BinaryFullArcs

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

def byVertex {U : Type} (x : V) (fallback : V → U) : List (V × U) → U
  | [] => fallback x
  | (v,r)::vs => if x = v then r else byVertex x fallback vs

@[noinline] def column {U : Type} (T : Tables V) (fallback a : V → U) :=
  let rows := T.vertices.map fun x => (x,a x)
  fun x => byVertex x fallback rows

theorem column_eq {U : Type} (u : Data k T I B) (fallback a : V → U) :
    column T fallback a = a := by
  funext x
  simp only [column,u.vertices]
  have m := I.complete x
  generalize I.vertices = vs at m ⊢
  induction vs with
  | nil => simp at m
  | cons v vs ih =>
    simp only [List.map_cons,byVertex]
    split
    · next e => rw [e]
    · next e => exact ih ((List.mem_cons.mp m).resolve_left e)

def addLink (T : Tables V) (tree : Wood V) (x y : V) : Wood V :=
  if tree.name x = tree.name y then tree else
    ⟨column T id (fun z=>if tree.name z = tree.name y then tree.name x else tree.name z),
      (x,y)::tree.links⟩

def scanLinks (T : Tables V) (tree : Wood V) : List (V × V) → Wood V
  | [] => tree
  | (x,y)::ps => scanLinks T (addLink T tree x y) ps

theorem scan_eq (u : Data k T I B) (tree : Wood V) (ps : List (V × V)) :
    scanLinks T tree ps = Wood.scan I tree ps := by
  induction ps generalizing tree with
  | nil => rfl
  | cons e ps ih =>
    cases e
    simp only [scanLinks,Wood.scan,ih,addLink,Wood.add,column_eq u,Growth.column_eq]

/-- For a forest starting from singletons, all names are read either
from the identity function or from the most recent vertex table. -/
def scanCost (k n : Nat) :=
  n*((k+1)*(16*(k+1)*(k+1)+16)+8)+4
end Rounding

end Flow

end Orienteering.Binary
