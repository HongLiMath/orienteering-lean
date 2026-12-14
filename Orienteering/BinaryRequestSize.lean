import Orienteering.BinaryEncodeRequests

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}
open Growth.Completion.Restricted.Series (Layout)
open Discount (Group Zone)
variable {A : V → Bool} {R : V × V → Bool} {vs : List V}
    {job : Group V} {jobs : List (Group V)} {d : Layout V} {β ρ : Rat} {a r : V}

def room (par : Parameters) (N b l : Nat) :=
  N+l+bookBits par N b l+bookBound par N+countAt par N

theorem input_size (u : Raw b I) (v : Bits.Size l g) (par : Parameters)
    (a r : V) (ρ : Rat) (nn : 0 ≤ β)
    (mem : req.asQuery ∈ (build par I a r g β ρ nn).queries) :
    BoundedInput (room par I.vertices.length b l) req := by
  have e : req.data.vertices.length = I.vertices.length :=
    (Evaluation.shape par I a r g ρ nn mem).size
  have h : Raw (queryBits par I.vertices.length b) req.data :=
    u.query par a r g ρ nn mem
  have z := radius_eq par I a r g ρ nn mem
  refine ⟨?_,h.mono ?_,?_⟩
  · rw [e]
    unfold room
    omega
  · unfold room bookBits
    omega
  · rw [z]
    exact v.mono (by unfold room;omega)

def requests (par : Parameters) (I : Instance V) (a r : V) (g ρ : Rat) (nn : 0 ≤ β) :=
  let z := build par I a r g β ρ nn
  Evaluation.allRequests par I (z.states I a r) (z.ports.length+2) a g nn

theorem requests_eq (par : Parameters) (I : Instance V) (a r : V)
    (g ρ : Rat) (nn : 0 ≤ β) :
    (requests par I a r g ρ nn).out.map Request.asQuery = (build par I a r g β ρ nn).queries :=
  Evaluation.requests_eq par I ((build par I a r g β ρ nn).states I a r)
    ((build par I a r g β ρ nn).ports.length+2) a g nn

theorem inputs (u : Raw b I) (v : Bits.Size l g) (par : Parameters)
    (a r : V) (ρ : Rat) (nn : 0 ≤ β) :
    ∀ x ∈ (requests par I a r g ρ nn).out, BoundedInput (room par I.vertices.length b l) x := by
  intro x mem
  apply input_size u v par a r ρ nn
  rw [← requests_eq]
  exact List.mem_map_of_mem mem

end Queries

end Orienteering.Binary
