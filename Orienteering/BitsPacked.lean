import Orienteering.BitsEntryPoly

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


open DP.Packed

/-- Monetary fields at the input of gather, including the newly
expanded entries before they are compared. -/
def packedStep (x y : V) (g : DP.Graph V) (e : DP.Arc V) (es : List (DP.Arc V)) :=
  let ps := (evaluate x y (normalize x y g) (es.map (edge x y))).out
  let z := edge x y e
  ps ++ (grow x y {z with emit := (shrink x y z.emit).out} ps).out

theorem packed_step_eq (x y : V) (g : DP.Graph V) (e : DP.Arc V) (es : List (DP.Arc V)) :
    packedStep x y g e es = (DP.expand e (DP.table g es)).map (row x y) := by
  unfold packedStep
  rw [Packed.same,evaluate_out]
  simp only [shrink_out]
  change _ ++ (grow x y (edge x y (edge x y e)) _).out = _
  rw [stable,grow_out,DP.expand,List.map_append]

def PackedValues (H : Nat) (x y : V) (g : DP.Graph V) :=
  (∀ es : List (DP.Arc V), es.Sublist g.edges →
    ∀ p ∈ (evaluate x y (normalize x y g) (es.map (edge x y))).out, EntrySize H p) ∧
  (∀ e es, (e::es).Sublist g.edges → ∀ p ∈ packedStep x y g e es, EntrySize H p)

theorem TableEntries.packed (h : TableEntries H G₀) (x y : V) :
    PackedValues H x y G₀ := by
  constructor
  · intro us sub p m
    rw [Packed.same,evaluate_out] at m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact h.1 us sub.subset sub.length_le q hq
  · intro e us sub p m
    rw [packed_step_eq] at m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact h.2 e us sub.subset sub.length_le q hq

theorem OuterDP.packed (h : OuterDP H σ I) (ne : x ≠ y)
    (m : G₀ ∈ (Evaluation.generate I (produce σ I) x y).out) :
    PackedValues H x y G₀ :=
  (h x y ne _ m).packed x y

end Orienteering.Bits
