import Orienteering.BinaryLane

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


def landNet (cfg : Landmarks.Config) (N k : Nat) (T : Tables V) (s t : V) (o : Offers V) :=
  let z := prepareNet T k (cfg.portCount N+2) (largeRows cfg N) (largeVolume cfg N)
    s t o.ports o.fixed o.rows
  (⟨z.out.2,z.work+4⟩ : Eval _)

def landNetCost (cfg : Landmarks.Config) (N k : Nat) :=
  prepareCost k (cfg.portCount N+2) (largeRows cfg N) (largeVolume cfg N) + 4

theorem Data.land_net (a : Data k T I B) (q d : Nat)
    (ne : a₀ ≠ b₁) (pos : 0 < R) (mem : R ∈ Grid.radii I) :
    let cfg := Landmarks.settingFor q d R
    let o := offersFor I a₀ b₁ (cfg.draft I a₀ b₁ R)
    let z := landNet (Landmarks.settingFor q d 0) I.vertices.length k T a₀ b₁ o
    NetworkCopy (emitBits I.vertices.length k (largeCap q d I.vertices.length)) z.out
      (Landmarks.networks I (Landmarks.settingFor q d) a₀ b₁ R) ∧
    z.work ≤ landNetCost (Landmarks.settingFor q d 0) I.vertices.length k := by
  let cfg := Landmarks.settingFor q d R
  let f := cfg.draft I a₀ b₁ R
  have card := large_card (Landmarks.settings q d pos).wp I a₀ b₁ R
  have sz := large_size I q d ne mem
  rw [Landmarks.networks,if_pos pos] at sz
  have e : emitted (f.makeBook I a₀ b₁) = emitted (f.makeBook I a₀ b₁) := rfl
  have h := a.prepare_copy (d := f) (s := a₀) (t := b₁) card e sz
  have w := (a.prepare_spec (d := f) a₀ b₁ card e).2.2
  simp only [Landmarks.networks,if_pos pos]
  exact ⟨h,Nat.add_le_add_right w 4⟩

end Orienteering.Binary
