import Orienteering.BitsLandPoly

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

/-- The data and shared price table used in assignedWalks and landWalks.
We quantify over all past sets and all guesses, without selecting a
successful one. -/
def LargeBounds (B : Nat) (I : Instance V) (a : V) (R : Rat) (cfg : Landmarks.Config) :=
  ∀ (x y : V) (lo hi : List V) (k : Nat),
    let N := I.vertices.length
    let J := (copyData (Landmarks.localRewards I a x y R lo hi) 4 (64*(N+k+1))).out
    let gs := (landmarkGuesses J cfg.k).out
    ∀ z ∈ (gridForGuesses cfg J x y gs).out, ∀ u : Landmarks.Guess V,
      GuessBounds B J cfg x y u z.1 ∧ GuessBounds B J cfg x y u z.2

theorem Raw.large (h : Raw b I) (a : V) (mem : R ∈ Grid.radii I) (q d : Nat) :
    LargeBounds (largeBits q d I.vertices.length b) I a R (Landmarks.settingFor q d R) := by
  have width : Size ((q+1)+radiusBits b) (Landmarks.settingFor q d R).width :=
    (Size.index (Nat.le_refl (q+1))).mul (h.radius mem)
  unfold LargeBounds
  simp only [copy_eq]
  intro x y lo hi k z hz u
  have j : Raw b (Landmarks.localRewards I a x y R lo hi) := h.muted _
  exact j.guess_at x y width hz u

theorem GuessBounds.mono (h : GuessBounds b I cfg x y guess t) (e : b ≤ c) :
    GuessBounds c I cfg x y guess t := by
  intro pins es edge j
  exact FlowSize.mono (h pins es edge j) e

theorem LargeBounds.mono (h : LargeBounds b I a R cfg) (e : b ≤ c) :
    LargeBounds c I a R cfg := by
  intro x y lo hi k N J gs z hz u
  obtain ⟨v,w⟩ := h x y lo hi k z hz u
  exact ⟨v.mono e,w.mono e⟩

theorem large_uniform (q d : Nat) :
    ∃ C t : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (b : Nat), Raw b I →
      ∀ a R, R ∈ Grid.radii I →
        LargeBounds (C*(I.vertices.length+b+1)^t) I a R (Landmarks.settingFor q d R) := by
  obtain ⟨C,t,h⟩ := Bivariate.uniform (f := largeBits q d) (large_bits_poly q d)
  exact ⟨C,t,fun _ _ I b raw a R mem => (raw.large a mem q d).mono (h _ _)⟩

end Orienteering.Bits
