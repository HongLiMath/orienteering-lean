import Orienteering.BinaryLoadedPoly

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

/-- The bound covers the execution on the materialized tables. The
construction of those tables is outside the cost of Loaded.run. -/
theorem run_loaded (par : Parameters) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (b : Nat)
      (h : Raw b I) (a r : V) (g β ρ : Rat) (nn : 0 ≤ β) (v : Bits.Size b g),
      let z := (load h v par a r ρ nn).run par I.vertices.length
      z.out = Evaluation.emitted (build par I a r g β ρ nn) ∧
      z.work ≤ C*(I.vertices.length+b+1)^d := by
  obtain ⟨C,d,t⟩ := uniform par
  refine ⟨C,d,?_⟩
  intro V inst I b h a r g β ρ nn v
  obtain ⟨e,w⟩ := loaded_spec h v par a r ρ nn
  exact ⟨e,Nat.le_trans w (t _ _)⟩

end Queries

end Orienteering.Binary
