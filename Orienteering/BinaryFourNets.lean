import Orienteering.BinaryParts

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


theorem Data.land_built (a : Data k T I B) (σ : Calibration.Choice)
    (ne : a₀ ≠ b₁) (pos : 0 < R) (mem : R ∈ Grid.radii I) :
    let N := I.vertices.length
    let cfg := Landmarks.settingFor breadth (level σ) 0
    let o := (partsFor σ I a₀ b₁ pos).land
    Built (emitBits N k (networkCap σ N)) (largeCap breadth (level σ) N)
      (landNetCost cfg N k) (landNet cfg N k T a₀ b₁ o)
      (Landmarks.networks I (Landmarks.settingFor breadth (level σ)) a₀ b₁ R) := by
  have u : largeCap breadth (level σ) I.vertices.length ≤ networkCap σ I.vertices.length := by
    simp only [networkCap,Evaluation.joint]; omega
  obtain ⟨q,r⟩ := a.land_net breadth (level σ) ne pos mem
  refine ⟨q.mono (emit_le k u),large_size I _ _ ne mem,?_,r⟩
  rw [Landmarks.networks,if_pos pos]
  exact endpoints_large _ _ _ _ _

theorem Data.four_nets (a : Data k T I B)
    (h : Data (subWidth (stepsize σ) I.vertices.length k) S (subdivide I (stepsize σ)) 0)
    (ne : a₀ ≠ b₁) (pos : 0 < R) (mem : R ∈ Grid.radii I) (v : Holds k p R) :
    let N := I.vertices.length
    let o := partsFor σ I a₀ b₁ pos
    Built (emitBits N k (networkCap σ N)) (networkCap σ N) (fourCost σ N k)
      (fourNets σ T S N k a₀ b₁ p o) (Calibration.builder σ I a₀ b₁ R) := by
  have z := a.land_built σ ne pos mem
  have y := fun j => a.lane_built (σ := σ) h a₀ b₁ pos j v
  have d := (y .saturated).merge_spec (y .dense)
  have q := z.merge_spec ((y .regular).merge_spec d)
  simp only [Calibration.builder,dif_pos pos]
  exact q

end Orienteering.Binary
