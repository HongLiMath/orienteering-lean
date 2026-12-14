import Orienteering.BinaryGeometryGaps

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type} [DecidableEq V]
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}
variable {L : DP.Labels V} {test₀ : V → Eval Bool} {A₀ : V → Bool} {α ω : Nat}
variable {guess : Guess V} {owners : V → Eval Bool}
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (Request prepareItem)

/-- The window schedules are built later, using this table. -/
structure Local (V : Type) where
  table : Tables V
  keep : List V
  edges : List (V × V)
  gaps : List (Queries.GapData V)
  back : List (V × Option V)

structure Correct (w : Nat) (z : Local V) (r : Request V) : Prop where
  data : Data w z.table r.data 0
  keep : z.keep = r.data.vertices.filter r.keep
  edges : z.edges = Queries.edgeList r.data.vertices r.asQuery.plan.allowed
  gaps : z.gaps = r.asQuery.plan.gaps.map (Queries.gapData r.data.vertices)
  back : z.back = Queries.names r.data.vertices r.restore

def prepare (par : Parameters) (T : Tables V) (k w : Nat)
    (o x y : V) (p q : Fraction) (xs ys : List V) (u : Guess V) :=
  let t := stateTable par T k w o x y p q xs ys u
  let r := positions par T k w o x y p q u
  let a := anchors par k T.vertices u
  let d := permit T.vertices w r ⟨q,0⟩ (posts x y u)
  let g := visit (oneGap T.vertices w r ⟨q,0⟩ x y) (gaps u.steps)
  let b := originalNames par T k w o x y p q u
  let setup := 32*(par.M*par.M+par.M+par.U+k+1)
  (⟨Local.mk t.out a.out d.out g.out b.out,
    t.work+a.work+d.work+g.work+b.work+setup⟩ : Eval _)

def prepCost (par : Parameters) (k w : Nat) :=
  let r := posCost par k w
  stateCost par k w+anchorsCost par k+permitCost w r 0 (2*par.M) k+
    visitCost par.M (gapCost w r 0 k)+nameCost par k w+32*(par.M*par.M+par.M+par.U+k+1)

def record (par : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (o y : V) (g : Rat) (nn : 0 ≤ β) (u : Guess V) : Request V :=
  let s := settings par I L i o y g β u
  let J := data par I L i j o y g β nn u
  ⟨s,J,u.fixed,board s J u,recover par I L i o y g β u,i,j,y⟩

theorem record_edges (par : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (o y : V) (g : Rat) (nn : 0 ≤ β) (u : Guess V) :
    (record par I L i j o y g nn u).asQuery.plan.allowed =
      Boundary.legal (settings par I L i o y g β u).p (posts (L.vertex i) y u) β :=
  allows (data par I L i j o y g β nn u) (settings par I L i o y g β u) u

theorem record_gaps (par : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (o y : V) (g : Rat) (nn : 0 ≤ β) (u : Guess V) :
    (record par I L i j o y g nn u).asQuery.plan.gaps =
      (gaps u.steps).map (Boundary.slot (settings par I L i o y g β u).p (L.vertex i) y β) :=
  Growth.Completion.Restricted.Series.Loops.Regions.Search.slots (data par I L i j o y g β nn u) (settings par I L i o y g β u) u
end Geometry

end Orienteering.Binary
