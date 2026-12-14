import Orienteering.BandAxisOuterCap

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {draft : Draft (Node V m)} {lo hi : Strip.State V} {s : Calibration.Choice}

open Calibration Series.Landmarks
variable {pos : 0 < R} {j₀ : Mode} {other : Program.Network V}


def laneSize (s : Calibration.Choice) (N : Nat) :=
  outerCap N (widthSub (stepsize s) N) (innerCap (config s) (orderSub (stepsize s) N))

theorem lane_poly (s : Calibration.Choice) : Poly (laneSize s) :=
  outside_poly (width_poly _) (composed (inner_poly _) (sub_poly _))

theorem lane_size (s : Calibration.Choice) (I : Instance V) (a b : V)
    (pos : 0 < R) (j : Mode) :
    FitsSize (lane s I a b pos j) (laneSize s I.vertices.length) := by
  have ok := inner_size (config s) (subdivide I (stepsize s)) (.inl a) (.inl b)
    (s.mesh R) (radiusOf R j) (Calibration.valid s j pos).nn
  have len : (subdivide I (stepsize s)).vertices.length = orderSub (stepsize s) I.vertices.length :=
    all_length ..
  rw [len] at ok
  have out := outer_size (draft := Calibration.draft s I a b j pos) a b R
    (RouteTable.steps I (stepsize s)) ok
  unfold laneSize
  rw [← steps_eq]
  exact out

def largeCap (q d N : Nat) := Carve.Scales.largeSize q d N +
  (Payload.landSize pairQuota (sampleQuota d) N + Payload.plainSize N + 2)

theorem large_poly (q d : Nat) : Poly (largeCap q d) := by
  have r := ((constant 2).times input).plus (constant 4)
  have u : Poly Payload.plainSize := Payload.cap_poly
    (((constant 1).times r).plus ((constant 4).times r))
  have y := Payload.cap_poly ((constant 7).times (Landmark.all_poly pairQuota (sampleQuota d)))
  exact (Carve.Scales.largeSize_poly q d).plus ((y.plus u).plus (constant 2))

theorem large_size (I : Instance V) (q d : Nat) (ne : a ≠ b₀) (mem : R ∈ Grid.radii I) :
    FitsSize (networks I (settingFor q d) a b₀ R) (largeCap q d I.vertices.length) := by
  obtain ⟨t,u⟩ := Carve.Scales.largeSize_bound I q d a b₀ ne R mem
  exact ⟨Nat.le_trans t (Nat.le_add_right ..),Nat.le_trans u (Nat.le_add_right ..),
    fun e m => Nat.le_trans (Payload.large (e := e) (d := d) (z := q)
      (I := I) (a := a) (t := b₀) (R := R) m) (Nat.le_add_left ..)⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
