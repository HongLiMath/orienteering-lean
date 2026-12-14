import Orienteering.BitsAllTables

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


omit [DecidableEq V] in
theorem Raw.length (h : Raw b I) (x y : V) (xs : List V) :
    Size ((b+1)*xs.length + b) (Orienteering.length I x y xs) := by
  induction xs generalizing x with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,Orienteering.length] using h.dist x y
  | cons u us ih =>
    rw [List.length_cons,Nat.mul_succ,Orienteering.length]
    exact ((h.dist x u).add (ih u)).mono (by omega)

theorem Raw.collect (h : Raw b I) (xs ys : List V) :
    Size ((b+1)*ys.length) (Orienteering.collect I xs ys) := by
  induction ys with
  | nil => exact Size.zero _
  | cons u us ih =>
    rw [Orienteering.collect,List.length_cons,Nat.mul_succ]
    split
    · exact ((h.prize u).add ih).mono (by omega)
    · exact ((Size.zero b).add ih).mono (by omega)

theorem Raw.value (h : Raw b I) (xs : List V) :
    Size ((b+1)*I.vertices.length) (Orienteering.value I xs) := h.collect xs _

theorem Raw.reward (h : Raw b I) (x y : V) (xs : List V) :
    Size ((b+1)*I.vertices.length) (Orienteering.reward I x y xs) := h.value _

omit [DecidableEq V] in
theorem Raw.step (h : Raw b I) (a x y : V) :
    Size (radiusBits b) (Grid.step I a x y) :=
  ((h.dist x y).add (h.dist a x)).sub (h.dist a y)

omit [DecidableEq V] in
theorem Raw.metric (h : Raw b I) (es : List (V × V)) :
    Size ((b+1)*es.length) (DP.total (Discount.metric I) es) :=
  Size.total (fun _ _ => h.dist _ _)

omit [DecidableEq V] in
theorem Raw.travel (h : Raw b I) (a x y : V) (xs : List V) :
    Size ((b+1)*xs.length+radiusBits b)
      (Orienteering.length I x y xs + I.d a x - I.d a y) :=
  (((h.length x y xs).add (h.dist a x)).sub (h.dist a y)).mono (by unfold radiusBits; omega)

end Orienteering.Bits
