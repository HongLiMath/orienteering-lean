import Orienteering.BitsEmitted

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

open Discount
variable {xs ys : List V} {es : List (V × V)} {bs : List (Discount.Block V)} {B : Rat}

variable {G₀ : DP.Graph V} {E : List (DP.Arc V)} {p₀ : DP.Entry V} {e : DP.Arc V}


theorem emitted_builder (σ : Calibration.Choice) (I : Instance V) (a y : V) (R : Rat) :
    Emitted I a (Calibration.builder σ I a y R) := by
  unfold Calibration.builder
  split
  next p =>
    have lane₀ (u : Mode) : Emitted I a (Calibration.lane σ I a y p u) :=
      emitted_book _ _ _ _
    have large₀ : Emitted I a
        (Landmarks.networks I (Landmarks.settingFor breadth (level σ)) a y R) := by
      rw [Landmarks.networks,if_pos p]
      exact emitted_book _ _ _ _
    exact large₀.combine ((lane₀ .regular).combine ((lane₀ .saturated).combine (lane₀ .dense)))
  exact fun _ m => False.elim (List.not_mem_nil m)

def generatedBits (σ : Calibration.Choice) (N b : Nat) :=
  let k := networkCap σ N
  directEntries N b + compiledBits (emitBits N b k) (N+1) k

theorem Raw.outer_entries (h : Raw b I) (σ : Calibration.Choice) (ne : a ≠ y)
    (mem : G₀ ∈ Program.family I (Calibration.builder σ I) (Grid.size I) a y) :
    TableEntries (generatedBits σ I.vertices.length b) G₀ := by
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp left
    exact (h.direct_entries a y t).mono (Nat.le_add_right ..)
  obtain ⟨R,rad,m⟩ := List.mem_flatMap.mp right
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,num,len⟩ := builder_size σ I a y ne R rad
  have arcs := h.emitted_arcs (emitted_builder σ I a y R) len
  exact (compiled_entries arcs num (Grid.size I) t).mono (Nat.le_add_left ..)

def OuterDP (H : Nat) (σ : Calibration.Choice) (I : Instance V) :=
  ∀ a y, a ≠ y → ∀ g ∈ (Evaluation.generate I (produce σ I) a y).out,
    TableEntries H g

theorem Raw.outer_dp (h : Raw b I) (σ : Calibration.Choice)
    (le : generatedBits σ I.vertices.length b ≤ H) : OuterDP H σ I := by
  intro a y ne g mem
  have eq := congrFun (congrFun (Evaluation.generate_eq I (produce σ I)) a) y
  rw [eq,produce_eq] at mem
  exact (h.outer_entries σ ne mem).mono le

end Orienteering.Bits
