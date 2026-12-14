import Orienteering.BitsFinalScan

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


/-- Binary digits in both magnitudes and a sign bit. Separators are
omitted in this lower bound on a table representation. -/
def digits (q : Rat) := (q.num.natAbs.log2+1) + (q.den.log2+1) + 1

def tally : List Rat → Nat
  | [] => 0
  | v :: vs => digits v + tally vs

def numbers (I : Instance V) (B : Rat) :=
  B :: (I.vertices.map I.w ++ I.vertices.flatMap fun x => I.vertices.map (I.d x))

def inputLength (I : Instance V) (B : Rat) :=
  I.vertices.length + tally (numbers I B)

theorem digits_size (v : Rat) : Size (digits v) v := by
  unfold digits
  exact ⟨Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow_mono (by omega)),
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow_mono (by omega))⟩

theorem tally_size {vs : List Rat} (m : t ∈ vs) : Size (tally vs) t := by
  induction vs with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons z vs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact (digits_size _).mono (Nat.le_add_right ..)
    · exact (ih m).mono (Nat.le_add_left ..)

omit [DecidableEq V] in
theorem input_size (I : Instance V) (B : Rat) :
    let c := tally (numbers I B)
    Raw c I ∧ Size c B := by
  refine ⟨⟨?_,?_⟩,tally_size List.mem_cons_self⟩
  · intro x y
    exact tally_size (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩)))
  · intro x
    exact tally_size (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x,I.complete x,rfl⟩)))

end Orienteering.Bits
