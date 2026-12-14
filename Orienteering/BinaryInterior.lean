import Orienteering.BinaryRecoverRead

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


def fromInterior (σ : Calibration.Choice) (I : Instance V) (s t : V) (B : Rat)
    (mode : Mode) (pos : 0 < R) :=
  let l := stepsize σ
  let A := subdivide I l
  let d := Calibration.draft σ I s t mode pos
  recoverRead I s t d R (RouteTable.steps I l)
    (innerCap (config σ) A.vertices.length) (tally (numbers I B))

theorem recovered_spec (σ : Calibration.Choice) (I : Instance V) (s t : V) (B : Rat)
    (mode : Mode) (pos : 0 < R) (mem : R ∈ Grid.radii I) :
    let l := stepsize σ
    let d := Calibration.draft σ I s t mode pos
    let z := fromInterior σ I s t B mode pos
    z.out = (RouteTable.outer I s t d (RouteTable.steps I l) R).extraWalks ∧
    z.work ≤ stateWork σ I.vertices.length (tally (numbers I B)) := by
  let l := stepsize σ
  let A := subdivide I l
  let d := Calibration.draft σ I s t mode pos
  have u := (input_size I B).1
  have f : FitsSize ((RouteTable.tab I s t d).network A (.inl s) (.inl t))
      (innerCap (config σ) A.vertices.length) :=
    inner_size (config σ) A (.inl s) (.inl t) (σ.mesh R) (radiusOf R mode)
      (Calibration.valid σ mode pos).nn
  obtain ⟨e,w⟩ := read_recovery u s t d (RouteTable.steps I l) f (u.radius mem)
  refine ⟨e,Nat.le_trans w ?_⟩
  have eq : (subdivide I l).vertices.length = orderSub l I.vertices.length := all_length ..
  change readWork I.vertices.length A.vertices.length l (RouteTable.steps I l)
    (innerCap (config σ) A.vertices.length) (tally (numbers I B)) ≤ _
  unfold A
  rw [eq,steps_eq]
  exact Nat.le_refl _

theorem binary_interior (σ : Calibration.Choice) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (s t : V) (B : Rat)
      (R : Rat) (mode : Mode) (pos : 0 < R), R ∈ Grid.radii I →
      let y := Calibration.draft σ I s t mode pos
      let z := fromInterior σ I s t B mode pos
      z.out = (RouteTable.outer I s t y (RouteTable.steps I (stepsize σ)) R).extraWalks ∧
      z.work ≤ C*(inputLength I B+1)^d := by
  obtain ⟨C,d,h⟩ := Bivariate.uniform (f := stateWork σ) (state_work_poly σ)
  refine ⟨C,d,?_⟩
  intro V dec I s t B R mode pos mem
  obtain ⟨e,w⟩ := recovered_spec σ I s t B mode pos mem
  exact ⟨e,Nat.le_trans w (h _ _)⟩

end Orienteering.Binary
