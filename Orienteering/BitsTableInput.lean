import Orienteering.BitsPlain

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

/-- Bounds on the actual arguments to the shared price computation.
All jobs can have different vertex types and distance functions. -/
structure TableInput (H : Nat) (js : List Job) (L η : Rat) (m : Nat) : Prop where
  count : Growth.Param.Size js m H
  data : ∀ v ∈ js, Raw H v.data
  cap : Size H L
  step : Size H η

theorem table_input (sz : Growth.Param.Size js m N)
    (data : ∀ v ∈ js, Raw b v.data) (cap : Size c L) (step : Size l η)
    (num : N ≤ H) (d : b ≤ H) (u : c ≤ H) (w : l ≤ H) : TableInput H js L η m :=
  ⟨⟨Nat.le_trans sz.jobs num,Nat.le_trans sz.ticks num,
    fun v mem => Nat.le_trans (sz.order v mem) num⟩,
    fun v mem => (data v mem).mono d,cap.mono u,step.mono w⟩

theorem TableInput.mono (h : TableInput N js L η m) (le : N ≤ H) :
    TableInput H js L η m := table_input h.count h.data h.cap h.step le le le le

theorem TableInput.price (a : TableInput H js L η m) :
    ∀ z ∈ grid js L η m, Size (gridBits H H) z :=
  grid_bound a.data a.count.order a.cap a.step a.count.ticks

def sampleBits (H : Nat) := gridBits H H + gridBits H H + 2

theorem TableInput.sample (a : TableInput H js L η m) :
    ∀ z ∈ Cuts.samples (grid js L η m), Size (sampleBits H) z := by
  intro z hz
  rcases List.mem_append.mp hz with base|extra
  · exact (a.price _ base).mono (by unfold sampleBits; omega)
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := List.mem_map.mp extra
  obtain ⟨_,_,u,v⟩ := endpoints_bound a.data a.count a.cap a.step mem
  exact (u.add v).half

theorem TableInput.time (a : TableInput H js L η m) (ht : t ∈ moments η m) :
    Size (H+H) t := moment_bound a.step a.count.ticks ht

theorem TableInput.scale (a : TableInput H js L η m) (hv : v ∈ js) (ht : t ∈ moments η m) :
    ∃ D, Data D (inputBits v.data.vertices.length (H+H)) v.data t :=
  ((a.data v hv).mono (Nat.le_add_right ..)).data (a.time ht)

end Orienteering.Bits
