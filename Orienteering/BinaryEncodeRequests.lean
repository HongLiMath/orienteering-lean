import Orienteering.BinaryEncodePacket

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

structure BoundedInput (k : Nat) (r : Request V) : Prop where
  length : r.data.vertices.length ≤ k
  data : Raw k r.data
  radius : Bits.Size k r.asQuery.scheme.g

def check (k : Nat) (r : Request V) (h : BoundedInput k r) : Checked k V :=
  ⟨encode k r,(encode_valid h.length h.data h.radius).data⟩

def checkAll (k : Nat) : (rs : List (Request V)) →
    (∀ r ∈ rs, BoundedInput k r) → List (Checked k V)
  | [],_ => []
  | r::rs,h => check k r (h r List.mem_cons_self) ::
      checkAll k rs (fun x m=>h x (List.mem_cons_of_mem r m))

theorem checked_all (h : ∀ r ∈ entries, BoundedInput k r) :
    Paired DescribesRequest (checkAll k entries h) entries := by
  induction entries with
  | nil => exact .nil
  | cons r rs ih =>
    have v := h r List.mem_cons_self
    rw [checkAll]
    exact .cons (encode_valid v.length v.data v.radius) (ih _)

theorem radius_eq {u : Query V} (par : Parameters) (I : Instance V) (a r : V)
    (g ρ : Rat) (nn : 0 ≤ β) (mem : u ∈ (build par I a r g β ρ nn).queries) :
    u.scheme.g = g := by
  change u ∈ allQueries par I _ _ a g β nn at mem
  obtain ⟨i,_,l⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,l⟩ := List.mem_flatMap.mp l
  obtain ⟨z,_,l⟩ := List.mem_flatMap.mp l
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp l
  rfl

end Queries

end Orienteering.Binary
