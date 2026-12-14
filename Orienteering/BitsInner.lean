import Orienteering.BitsRadius

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}
open Calibration
variable {σ : Calibration.Choice} {mode : Mode}

/-- Every request in the table returned by priceAt, paired with every
consecutive pair returned by that same call. -/
def InnerBounds (B : Nat) (d : Parameters) (I : Instance V) (x y : V)
    (g ρ : Rat) (nn : 0 ≤ β) :=
  let z := build d I x y g β ρ nn
  let table := (priceAt d I x y g nn z.ports).out
  ∀ e ∈ table.1, ∀ a ∈ table.2,
    requestSize B d e.asQuery z.limit a.1 ∧ requestSize B d e.asQuery z.limit a.2

theorem Raw.inner (h : Raw b I) (d : Parameters) (x y : V) (u : Size l g)
    (ρ : Rat) (nn : 0 ≤ β) :
    InnerBounds (requestBits d I.vertices.length b l) d I x y g ρ nn := by
  unfold InnerBounds
  intro z table e mem a pair
  obtain ⟨left,right,_⟩ := priceAt_spec d I x y g ρ nn
  have q : e.asQuery ∈ z.queries := by
    rw [show z.queries = table.1.map Request.asQuery from left.symm]
    exact List.mem_map.mpr ⟨e,mem,rfl⟩
  have p : (a.1,a.2) ∈ neighbors z.grid := by
    rw [show neighbors z.grid = table.2 from right.symm]
    exact pair
  exact h.request d x y u ρ nn q p

def LaneBounds (B : Nat) (σ : Calibration.Choice) (I : Instance V) (x y : V)
    (hR : 0 < R) (mode : Mode) :=
  InnerBounds B (config σ) (subdivide I (stepsize σ)) (.inl x) (.inl y)
    (σ.mesh R) (radiusOf R mode) (Calibration.valid σ mode hR).nn

theorem Raw.lane (h : Raw b I) (σ : Calibration.Choice) (x y : V)
    (mem : R ∈ Grid.radii I) (hR : 0 < R) (mode : Mode) :
    LaneBounds (laneBits σ I.vertices.length b) σ I x y hR mode := by
  have a := (h.subdivision (stepsize σ)).inner (config σ) (.inl x) (.inl y)
    (mesh_size σ (h.radius mem)) (radiusOf R mode) (Calibration.valid σ mode hR).nn
  have eq : (subdivide I (stepsize σ)).vertices.length = orderSub (stepsize σ) I.vertices.length :=
    all_length ..
  rw [eq] at a
  exact a

end Orienteering.Bits
