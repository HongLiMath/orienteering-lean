import Orienteering.BitsWalk

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

open Growth.Completion.Restricted.Series
open Loops.Accuracy (extent stepSize times)
variable {cfg : Landmarks.Config} {guess : Landmarks.Guess V} {A : V → Bool}
open Calibration
variable {σ : Calibration.Choice}
variable {js : List Job} {H D : Nat} {v : Job}

open Discount
variable {xs ys : List V} {es : List (V × V)} {bs : List (Discount.Block V)} {B : Rat}


def BlockSizes (b : Nat) (bs : List (Discount.Block V)) :=
  ∀ r ∈ bs, Size b r.weight

theorem BlockSizes.filter (h : BlockSizes b bs) (p : Discount.Block V → Bool) :
    BlockSizes b (bs.filter p) :=
  fun q m => h q (List.mem_filter.mp m).1

theorem BlockSizes.earned (h : BlockSizes b bs) (es : List (V × V)) :
    Size ((1+b+1)*bs.length) (Growth.Completion.Restricted.Series.earned bs es) := by
  unfold Growth.Completion.Restricted.Series.earned
  apply Size.total
  intro u m
  split
  · exact Size.two.mul (h u m)
  · exact Size.zero _

def tripBits (b c n m : Nat) := 1+(1+c+1)*m+(b+1)*n+1

theorem Raw.profit (h : Raw b I) (d : BlockSizes c bs) (es : List (V × V)) :
    Size (tripBits b c es.length bs.length) (Landmark.profit I bs es) :=
  (Size.two.mul (d.earned es)).sub (h.metric es)

theorem Raw.bill (h : Raw b I) (d : BlockSizes c bs) (xs es : List (V × V)) :
    Size (tripBits b c es.length bs.length) (Landmark.bill I bs xs es) := by
  have u : BlockSizes c (Landmark.available bs xs) := d.filter _
  have l : (1+c+1)*(Landmark.available bs xs).length ≤ (1+c+1)*bs.length :=
    Nat.mul_le_mul_left _ (List.length_filter_le ..)
  exact ((h.metric es).sub (u.earned es)).mono (c := tripBits b c es.length bs.length) (by unfold tripBits; omega)

theorem Raw.trip_prices [DecidableEq V] (h : Raw b I) (A : V → Bool) (t : Size j g)
    (ns : bs ⊆ Discount.increments (Growth.run I A g).periods)
    (le : bs.length ≤ frameRoom I.vertices.length) (cost : es.length ≤ n) (old : List (V × V)) :
    let H := tripBits b (growthBits I.vertices.length b j) n (frameRoom I.vertices.length)
    Size H (Landmark.profit I bs es) ∧ Size H (Landmark.bill I bs old es) := by
  have q : BlockSizes (growthBits I.vertices.length b j) bs :=
    fun u m => h.increments A t u (ns m)
  have v := Nat.mul_le_mul_left (1+growthBits I.vertices.length b j+1) le
  have e := Nat.mul_le_mul_left (b+1) cost
  exact ⟨(h.profit q es).mono (by unfold tripBits; omega),
    (h.bill q old es).mono (by unfold tripBits; omega)⟩

end Orienteering.Bits
