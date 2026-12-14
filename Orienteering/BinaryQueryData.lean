import Orienteering.BinaryRingPoly

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}

/-- Both sides of a gap and the admissible edges are stored as lists.
The restoration table is used only when the proposals are submitted. -/
structure GapData (V : Type) where
  left : V
  right : V
  low : List V
  high : List V

def GapData.slot (z : GapData V) : Discount.Gap.Slot V :=
  ⟨z.left,z.right,fun x=>decide (x ∈ z.low),fun x=>decide (x ∈ z.high)⟩

structure Packet (V : Type) where
  input : Movement.Input V
  radius : Fraction
  base : List V
  allowed : List (V × V)
  gaps : List (GapData V)
  origin : V
  tip : V
  last : V
  start : Nat
  stop : Nat
  back : List (V × Option V)

def Packet.plan (u : Packet V) : Completion.Plan V :=
  ⟨[],u.gaps.map GapData.slot,fun e=>decide (e ∈ u.allowed),
    u.input.table.vertices.length,u.origin,u.input.base,u.last,0,1⟩

def Packet.restore (u : Packet V) (v : V) :=
  (u.back.lookup v).join

def Packet.bases (u : Packet V) (v : V) := decide (v ∈ u.base)

structure Valid (k : Nat) (u : Packet V) (req : Request V) : Prop where
  input : Movement.Describes k u.input req
  radius : Holds k u.radius req.asQuery.scheme.g
  base : Forest.Flags k u.base req.asQuery.scheme.base
  edges : u.allowed.length ≤ k*k
  sides : ∀ z ∈ u.gaps, z.low.length ≤ k ∧ z.high.length ≤ k
  plan : u.plan = req.asQuery.plan
  count : u.back.length ≤ k
  back : u.restore = req.restore
  tip : u.tip = req.tip
  start : u.start = req.start
  stop : u.stop = req.stop

variable {u : Packet V}

theorem Valid.data (v : Valid k u req) : ∃ I B, Data k u.input.table I B :=
  ⟨req.data,v.input.data⟩

theorem Valid.bases (v : Valid k u req) : u.bases = req.asQuery.scheme.base :=
  funext (Flow.flag_bit v.base)

end Queries

end Orienteering.Binary
