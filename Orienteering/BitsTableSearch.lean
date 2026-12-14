import Orienteering.BitsTableInput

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
open Calibration
variable {σ : Calibration.Choice}
variable {js : List Job} {H D : Nat} {v : Job}

def locateBits (H : Nat) := probing (inputBits H (H+H)) (2*H+1) (3*H)

theorem locate_bits_poly : Poly locateBits :=
  probing_poly ((Poly.constant 3).times Poly.input)
    (input_poly Poly.input (Poly.input.plus Poly.input))
    (((Poly.constant 2).times Poly.input).plus (Poly.constant 1))

/-- The metered branch condition at the start of changeAt. -/
def AtSearch (v : Job) (t u : Rat) (e : Test v.U) :=
  letI := v.eq
  ¬(ask v.data v.keep t e 0 || !ask v.data v.keep t e u) = true

theorem TableInput.locate (a : TableInput H js L η m) (hv : v ∈ js)
    (ht : t ∈ moments η m) (e : Test v.U) (go : AtSearch v t (Growth.Param.top L js) e)
    (le : k ≤ 3*v.data.vertices.length) :
    letI := v.eq
    let w := (PriceGrid.locate v.data v.keep t e ⟨0,Growth.Param.top L js⟩ k).out
    Endpoints (gridBits H H) w ∧
    ∀ i j, ∀ z ∈ roundTerms v.data v.keep t w k i j, Size (locateBits H) z := by
  letI := v.eq
  let u := Growth.Param.top L js
  have sz := a.count.order v hv
  have h := top_bound a.cap a.data
  have z : 0 ≤ u := top_nonnegative ..
  have ok : Brackets (ask v.data v.keep t e) ⟨0,u⟩ := by
    simp [AtSearch] at go
    refine ⟨?_,go.1,go.2⟩
    have ne : (0:Rat) ≠ u := by
      intro same
      have f := go.1
      rw [same] at f
      exact Bool.false_ne_true (f.symm.trans go.2)
    exact Rat.lt_of_le_of_ne z ne
  obtain ⟨D,d⟩ := a.scale hv ht
  have b := d.locate v.keep e ok (j := 2*H+1) ⟨Size.zero _,h⟩ (Nat.le_trans le
    (Nat.mul_le_mul_left 3 sz))
  have input := input_mono (b := H+H) sz
  exact ⟨b.1.mono (by unfold gridBits priceBits crossingBits; omega),
    fun i j r m => (b.2.1 i j r m).mono
      (by unfold locateBits probing priceBits crossingBits; omega)⟩

def replayBits (H j : Nat) := inputBits H (H+H) + j + 2*(5*(3*H)+3)

theorem TableInput.growing (a : TableInput H js L η m) (hv : v ∈ js)
    (ht : t ∈ moments η m) (value : Size j g) (le : k ≤ 3*v.data.vertices.length) :
    letI := v.eq
    ∀ i, Size (replayBits H j)
      (evalTerm v.data (PriceGrid.runTo v.data v.keep t k g).out i) := by
  letI := v.eq
  obtain ⟨D,d⟩ := a.scale hv ht
  have sz := a.count.order v hv
  have q := input_mono (b := H+H) sz
  intro i
  rw [PriceGrid.runTo_eq]
  exact (d.term_size v.keep value k i).mono (by unfold replayBits; omega)

end Orienteering.Bits
