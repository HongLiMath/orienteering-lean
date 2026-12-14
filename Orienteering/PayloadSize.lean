import Orienteering.PayloadLandmark

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

open Discount.Landmark Landmarks
variable {task : Landmarks.Task V} {d : Settings V} {u v a t : V} {D B R : Rat}
  {c : Config} {q : Guess V} {w₁ w₂ : Landmark.Proposal V}

open Discount.Carve Program Poly
variable {depth extra E : Nat} (sc : Scales (extra+3) (variationFactor depth) E)

def inputSize (N : Nat) :=
  sc.combinedSize N + (landSize pairQuota (sampleQuota sc.fineDepth) N + plainSize N + 2) +
    (windowSize extra N + plainSize N + 2)

theorem input_bound (I : Instance V) :
    NetworkSize I (sc.windowBuilder I) (inputSize sc I.vertices.length) := by
  intro a t ne R mem
  obtain ⟨v,u⟩ := sc.combinedSize_le I a t ne R mem
  have grow : sc.combinedSize I.vertices.length ≤ inputSize sc I.vertices.length :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  refine ⟨Nat.le_trans v grow,Nat.le_trans u grow,?_⟩
  intro e m
  rcases List.mem_append.mp m with j|j
  · obtain ⟨f,hit,rfl⟩ := List.mem_map.mp j
    exact Nat.le_trans (large (e:=f) (I:=I) (a:=a) (t:=t) (R:=R)
      (d:=sc.fineDepth) (z:=depth) hit)
        (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
  obtain ⟨f,hit,rfl⟩ := List.mem_map.mp j
  exact Nat.le_trans (window (e:=f) (I:=I) (a:=a) (t:=t) (R:=R) (sc:=sc) hit)
    (Nat.le_add_left ..)

theorem cap_poly {f : Nat → Nat} (p : Poly f) :
    Poly (fun N => capAt 1 1 N (f N)) := by
  have h := p.plus ((constant 6).times input)
  have q := (h.plus h).plus (constant 1)
  exact ((constant 2).times ((p.plus (q.times (constant 3))).plus (constant 2))).plus (constant 1)

theorem input_poly : Poly (inputSize sc) := by
  have r := ((constant 2).times input).plus (constant 4)
  have u : Poly plainSize := cap_poly (((constant 1).times r).plus ((constant 4).times r))
  have y := cap_poly ((constant 7).times (all_poly pairQuota (sampleQuota sc.fineDepth)))
  have z := (constant (extra/2+1+1)).times (input.plus (constant 2))
  exact (sc.combinedSize_poly.plus ((y.plus u).plus (constant 2))).plus
    ((z.plus u).plus (constant 2))

end Orienteering.Growth.Completion.Payload
