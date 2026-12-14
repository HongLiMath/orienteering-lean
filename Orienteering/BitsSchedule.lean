import Orienteering.BitsJobs

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

def scheduleBits (d : Parameters) (N l : Nat) :=
  (factor d.M d.F*(N+1) + (d.C+l)) +
  ((d.C+l) + Carve.Precision.factor N d.M (4*Search.budget d.M d.K d.C))

theorem schedule_size (d : Parameters) (N : Nat) (u : Size l g) :
    Size (scheduleBits d N l) (Search.ceiling d N g) ∧
    Size (scheduleBits d N l) (spacingAt d N g) := by
  have a := (Size.index (Nat.le_refl d.C)).mul u
  have q := (Size.index (Nat.le_refl (factor d.M d.F*(N+1)))).mul a
  have r := a.div (Size.index (Nat.le_refl
    (Carve.Precision.factor N d.M (4*Search.budget d.M d.K d.C))))
  exact ⟨q.mono (Nat.le_add_right ..),r.mono (Nat.le_add_left ..)⟩

def bookBits (d : Parameters) (N b l : Nat) := queryBits d N b + scheduleBits d N l

theorem Raw.book (h : Raw b I) (d : Parameters) (a y : V) (u : Size l g)
    (ρ : Rat) (nn : 0 ≤ β) :
    let N := I.vertices.length
    let z := build d I a y g β ρ nn
    let B := bookBits d N b l
    (∀ q ∈ z.tasks, Raw B q.data) ∧ Size B z.limit ∧ Size B z.mesh := by
  obtain ⟨c,e⟩ := schedule_size d I.vertices.length u
  exact ⟨fun q m => (h.jobs d a y g ρ nn q m).mono (Nat.le_add_right ..),
    c.mono (Nat.le_add_left ..),e.mono (Nat.le_add_left ..)⟩

def endpointBits (d : Parameters) (N b l : Nat) :=
  gridBits (order d N) (bookBits d N b l)

theorem Raw.price_pair (h : Raw b I) (d : Parameters) (a y : V) (u : Size l g)
    (ρ : Rat) (nn : 0 ≤ β)
    (pair : (s,r) ∈ (priceAt d I a y g nn (build d I a y g β ρ nn).ports).out.2) :
    let B := endpointBits d I.vertices.length b l
    0 ≤ s ∧ s ≤ r ∧ Size B s ∧ Size B r := by
  rw [(priceAt_spec d I a y g ρ nn).2.1] at pair
  obtain ⟨tasks,c,e⟩ := h.book d a y u ρ nn
  exact endpoints_bound tasks (batch_order d I a y g ρ nn) c e pair

end Orienteering.Bits
