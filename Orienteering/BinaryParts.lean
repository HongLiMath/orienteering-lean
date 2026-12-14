import Orienteering.BinaryMerge

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}

variable {S : Tables (Node V (stepsize σ))}


structure Parts (σ : Calibration.Choice) (V : Type) where
  land : Offers V
  lanes : Mode → Offers (Node V (stepsize σ))

def partsFor (σ : Calibration.Choice) (I : Instance V) (s t : V) (pos : 0 < R) : Parts σ V :=
  let c := Landmarks.settingFor breadth (level σ) R
  ⟨offersFor I s t (c.draft I s t R),laneOffers σ I s t pos⟩

def fourNets (σ : Calibration.Choice) (T : Tables V) (J : Tables (Node V (stepsize σ)))
    (N k : Nat) (s t : V) (p : Fraction) (o : Parts σ V) :=
  let u := landNet (Landmarks.settingFor breadth (level σ) 0) N k T s t o.land
  let f := fun j => laneNet σ N k T J s t p (o.lanes j)
  merge u (merge (f .regular) (merge (f .saturated) (f .dense)))

def fourCost (σ : Calibration.Choice) (N k : Nat) :=
  let h := laneNetCost σ N k
  let g := landNetCost (Landmarks.settingFor breadth (level σ) 0) N k
  let n := laneSize σ N
  let m := largeCap breadth (level σ) N
  let l := Evaluation.joint n n
  mergeCost m (Evaluation.joint n l) g (mergeCost n l h (mergeCost n n h h))

theorem Data.lane_built (a : Data k T I B)
    (h : Data (subWidth (stepsize σ) I.vertices.length k) S (subdivide I (stepsize σ)) 0)
    (s t : V) (pos : 0 < R) (j : Mode) (v : Holds k p R) :
    let N := I.vertices.length
    let z := laneNet σ N k T S s t p (laneOffers σ I s t pos j)
    Built (emitBits N k (networkCap σ N)) (laneSize σ N) (laneNetCost σ N k)
      z (Calibration.lane σ I s t pos j) := by
  have u : laneSize σ I.vertices.length ≤ networkCap σ I.vertices.length := by
    simp only [networkCap,Evaluation.joint]; omega
  obtain ⟨q,r⟩ := a.lane_net (σ := σ) h s t pos j v
  exact ⟨q.mono (emit_le k u),lane_size σ I s t pos j,endpoints_lane σ I s t pos j,r⟩

end Orienteering.Binary
