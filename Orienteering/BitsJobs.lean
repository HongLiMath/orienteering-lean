import Orienteering.BitsImpose

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

def queryBits (d : Parameters) (N b : Nat) := inputBits N b + 2*d.M

theorem Raw.item (h : Raw b I) (L : DP.Labels V) (i j : Nat) (a y : V)
    (g : Rat) (nn : 0 ≤ β) (ok : Bounded d.M d.U w) :
    Raw (queryBits d I.vertices.length b) (Search.item d I L i j a y g β nn w).task.data := by
  let x := L.vertex i
  have l := posts_bound x y ok
  exact (h.local_data L i j a x (posts x y w) nn (trim d I x g β w)).mono
    (Nat.add_le_add_left l _)

theorem Raw.query (h : Raw b I) (d : Parameters) (a y : V) (g ρ : Rat) (nn : 0 ≤ β)
    (mem : u ∈ (build d I a y g β ρ nn).queries) :
    Raw (queryBits d I.vertices.length b) u.task.data := by
  change u ∈ allQueries d I _ _ a g β nn at mem
  obtain ⟨i,_,l⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,l⟩ := List.mem_flatMap.mp l
  obtain ⟨z,_,l⟩ := List.mem_flatMap.mp l
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp l
  exact h.item _ _ _ _ _ _ _ ((guess_mem I).mp m)

theorem Raw.jobs (h : Raw b I) (d : Parameters) (a y : V) (g ρ : Rat) (nn : 0 ≤ β) :
    ∀ q ∈ (build d I a y g β ρ nn).tasks, Raw (queryBits d I.vertices.length b) q.data := by
  intro q mem
  obtain ⟨u,l,rfl⟩ := List.mem_map.mp mem
  exact h.query d a y g ρ nn l

end Orienteering.Bits
