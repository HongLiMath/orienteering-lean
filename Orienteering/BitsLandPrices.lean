import Orienteering.BitsLane

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

open Growth.Completion.Restricted.Series
open Loops.Accuracy (extent stepSize times)
variable {cfg : Landmarks.Config} {guess : Landmarks.Guess V} {A : V → Bool}

def extentBits (N b : Nat) := 4+(N+1)+b

omit [DecidableEq V] in
theorem extent_size (I : Instance V) (a : Size b R) :
    Size (extentBits I.vertices.length b) (extent I R) :=
  ((Size.nat (m := 12) (b := 4) (by decide)).mul (Size.index (Nat.le_refl _))).mul a

def landDataBits (cfg : Landmarks.Config) (N b c : Nat) :=
  b + extentBits N c + (c + cfg.factor N)

def landPriceBits (cfg : Landmarks.Config) (N b c : Nat) :=
  gridBits (cfg.order N) (landDataBits cfg N b c)

omit [DecidableEq V] in
theorem Raw.screen (h : Raw b I) (cfg : Landmarks.Config) (x : V)
    (u : Landmarks.Guess V) : Raw b (u.data cfg I x) :=
  h.focus _ _

theorem Raw.land_jobs (h : Raw b I) (x y : V) (cfg : Landmarks.Config) (c : Nat) :
    ∀ r ∈ cfg.jobs I x y, Raw (landDataBits cfg I.vertices.length b c) r.data := by
  intro r m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact (h.screen cfg x u).mono (by unfold landDataBits; omega)

theorem Raw.land_pair (h : Raw b I) (x y : V) (a : Size c cfg.width)
    (pair : (s,r) ∈ (gridForGuesses cfg I x y (landmarkGuesses I cfg.k).out).out) :
    let B := landPriceBits cfg I.vertices.length b c
    0 ≤ s ∧ s ≤ r ∧ Size B s ∧ Size B r := by
  rw [(guess_spec ..).1,(grid_for_guesses ..).1] at pair
  have l := (extent_size I a).mono (c := landDataBits cfg I.vertices.length b c)
    (by unfold landDataBits; omega)
  have st : Size (landDataBits cfg I.vertices.length b c) (cfg.step I.vertices.length) :=
    (a.div (Size.index (Nat.le_refl (cfg.factor I.vertices.length)))).mono
      (by unfold landDataBits; omega)
  exact endpoints_bound (h.land_jobs x y cfg c) (cfg.job_size I x y) l st pair

end Orienteering.Bits
