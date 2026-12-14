import Orienteering.BitsPacked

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

theorem prepared_length (I : Instance V) (a y : V) (gs : List (DP.Graph V))
    (m : xs ∈ (prepared a y gs).out) : xs.length ≤ I.vertices.length := by
  rw [(prepared_eq ..).1] at m
  obtain ⟨g,_,p⟩ := List.mem_flatMap.mp m
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp p
  exact Packed.width I a y _

theorem play_length (I : Instance V) (src : Source V) (a y : V) (us : List V)
    (m : xs ∈ (play I src a y us).out) : xs.length ≤ I.vertices.length+1 := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons v us ih =>
    rcases List.mem_append.mp m with head|tail
    · rcases List.mem_append.mp head with left|right
      · obtain ⟨p,t,rfl⟩ := List.mem_map.mp left
        rw [List.length_append]
        exact Nat.succ_le_succ (prepared_length I _ _ _ t)
      · obtain ⟨p,t,rfl⟩ := List.mem_map.mp right
        exact Nat.succ_le_succ (prepared_length I _ _ _ t)
    · exact ih tail

theorem winner_length (I : Instance V) (a y : V) (B : Rat) (ps : List (List V))
    (h : ∀ p ∈ ps, p.length ≤ n) : (winner I a y B ps).out.length ≤ n := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp h
    simp only [winner]
    split
    · exact l
    · exact ih r

def finalBits (N b : Nat) := (b+1)*(N+1)+b

def ScanSize (H : Nat) (I : Instance V) (a y : V) (xs : List V) :=
  Size H (Orienteering.length I a y xs) ∧ Size H (Orienteering.reward I a y xs)

theorem Raw.scan (h : Raw b I) (a y : V) (len : xs.length ≤ I.vertices.length+1)
    (le : finalBits I.vertices.length b ≤ H) : ScanSize H I a y xs := by
  unfold finalBits at le
  exact ⟨(h.length a y xs).mono (Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ len) b) le),
    (h.reward a y xs).mono (by rw [Nat.mul_succ] at le; omega)⟩

def FinalScan (H : Nat) (σ : Calibration.Choice) (I : Instance V) :=
  ∀ (a y : V) (B : Rat),
    let ps := (play I (produce σ I) a y (pivots I a y)).out
    (∀ p ∈ ps, ScanSize H I a y p) ∧
    (∀ qs, qs ⊆ ps → ScanSize H I a y (winner I a y B qs).out)

theorem Raw.final_scan (h : Raw b I) (σ : Calibration.Choice)
    (le : finalBits I.vertices.length b ≤ H) : FinalScan H σ I := by
  unfold FinalScan
  intro a y B ps
  have l : ∀ p ∈ ps, p.length ≤ I.vertices.length+1 := fun _ m => play_length I _ _ _ _ m
  exact ⟨fun p m => h.scan a y (l p m) le,fun qs sub =>
    h.scan a y (winner_length I a y B qs (fun p m => l p (sub m))) le⟩

end Orienteering.Bits
