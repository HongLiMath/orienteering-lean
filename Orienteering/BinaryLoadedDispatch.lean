import Orienteering.BinaryRequestSize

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

/-- Materialized tables used by the multiplier search. -/
structure Loaded (k : Nat) (V : Type) [DecidableEq V] where
  data : List (Checked k V)
  limit : Fraction
  mesh : Fraction

def load (u : Raw b I) (v : Bits.Size l g) (par : Parameters)
    (a r : V) (ρ : Rat) (nn : 0 ≤ β) : Loaded (room par I.vertices.length b l) V :=
  let k := room par I.vertices.length b l
  let rs := (requests par I a r g ρ nn).out
  ⟨checkAll k rs (inputs u v par a r ρ nn),input k (ceiling par I.vertices.length g),
    input k (spacingAt par I.vertices.length g)⟩

def Loaded.run (par : Parameters) (N : Nat) (z : Loaded k V) :=
  dispatch par k N z.data z.limit z.mesh

theorem loaded_spec (u : Raw b I) (v : Bits.Size l g) (par : Parameters)
    (a r : V) (ρ : Rat) (nn : 0 ≤ β) :
    let k := room par I.vertices.length b l
    let z := load u v par a r ρ nn
    let y := z.run par I.vertices.length
    y.out = Evaluation.emitted (build par I a r g β ρ nn) ∧
      y.work ≤ dispatchCost par k I.vertices.length := by
  have h := checked_all (inputs u v par a r ρ nn)
  have eq := requests_eq par I a r g ρ nn
  have c := (book_size par I a r g ρ nn).2.1
  rw [← eq,List.length_map] at c
  obtain ⟨_,d,t⟩ := u.book par a r v ρ nn
  have le : bookBits par I.vertices.length b l ≤ room par I.vertices.length b l := by
    unfold room
    omega
  have m : countAt par I.vertices.length ≤ room par I.vertices.length b l := Nat.le_add_left ..
  have num : (requests par I a r g ρ nn).out.length ≤ room par I.vertices.length b l := by
    unfold room
    omega
  exact dispatch_book h eq (fun _ e=>Evaluation.shape par I a r g ρ nn e)
    (fun _ e=>Evaluation.query_depth par I a r g ρ nn e)
    (Holds.of_input (d.mono le)) (Holds.of_input (t.mono le)) rfl m num

end Queries

end Orienteering.Binary
