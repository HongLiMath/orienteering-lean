import Orienteering.BinaryFourNets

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


structure Batch (σ : Calibration.Choice) (V : Type) where
  x : V
  y : V
  parts : Parts σ V

def batchFor (σ : Calibration.Choice) (I : Instance V) (s t x y : V) : Batch σ V :=
  let p := if v : 0 < I.d x y then partsFor σ I s t v
    else ⟨⟨[],[],[]⟩,fun _ => ⟨[],[],[]⟩⟩
  ⟨x,y,p⟩

def radiusNet (σ : Calibration.Choice) (T : Tables V) (J : Tables (Node V (stepsize σ)))
    (N k : Nat) (s t : V) (a : Batch σ V) :=
  let r := lookup k (a.x,a.y) T.dist
  let pos := less (k+1) zero r.out
  let z := if pos.out then fourNets σ T J N k s t r.out a.parts
    else (⟨Net.mk 0 [],1⟩ : Eval _)
  (⟨z.out,r.work+pos.work+z.work+8⟩ : Eval _)

def radiusNetCost (σ : Calibration.Choice) (N k : Nat) :=
  readCost k+lessCost (k+1)+(fourCost σ N k+1)+8

theorem Data.radius_net (a : Data k T I B)
    (h : Data (subWidth (stepsize σ) I.vertices.length k) S (subdivide I (stepsize σ)) 0)
    (ne : a₀ ≠ b₁) (x y : V) :
    let N := I.vertices.length
    let z := radiusNet σ T S N k a₀ b₁ (batchFor σ I a₀ b₁ x y)
    NetworkCopy (emitBits N k (networkCap σ N)) z.out (Calibration.builder σ I a₀ b₁ (I.d x y)) ∧
    z.work ≤ radiusNetCost σ N k := by
  have mem : I.d x y ∈ Grid.radii I :=
    List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩
  have test := (Holds.zero k).lt (a.dist_holds x y)
  have pay := Nat.add_le_add_right (a.dist_work x y) (lessCost (k+1))
  by_cases pos : 0 < I.d x y
  · have b := a.four_nets (σ := σ) h ne pos mem (a.dist_holds x y)
    simp only [radiusNet,batchFor,dif_pos pos,if_pos (test.mpr pos),less_work]
    exact ⟨b.copy,Nat.add_le_add_right (Nat.add_le_add pay (Nat.le_succ_of_le b.time)) _⟩
  · simp only [radiusNet,batchFor,dif_neg pos,if_neg (mt test.mp pos),less_work,Calibration.builder]
    exact ⟨⟨rfl,.nil⟩,Nat.add_le_add_right (Nat.add_le_add pay (Nat.le_add_left ..)) _⟩

end Orienteering.Binary
