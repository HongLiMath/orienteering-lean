import Orienteering.BinaryAllPoly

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


theorem refined_tables (h : Raw b I) (l : Nat) :
    let k := (subdivide I l).vertices.length + subdivisionBits b l
    Data k (tables (subdivide I l) 0 k) (subdivide I l) 0 :=
  tables_data ((h.subdivision l).mono (Nat.le_add_left ..)) (Size.zero _) (Nat.le_add_right ..)

def recoverRead (I : Instance V) (s t : V) (d : Draft (Node V l)) (R : Rat)
    (n m b : Nat) :=
  let A := subdivide I l
  let k := A.vertices.length + subdivisionBits b l
  let f := RouteTable.tab I s t d
  let net := f.network A (.inl s) (.inl t)
  let z := readNet (emitBits A.vertices.length k m) net
  let c := radiusBits b
  let w := recoverAll I.vertices (tables A 0 k) k n m c s t f.ports z.out (input c R)
  (⟨w.out,z.work+w.work+16*(c+1)⟩ : Eval _)

def readWork (N U l n m b : Nat) :=
  let k := U + subdivisionBits b l
  netCost (emitBits U k m) m + allCost N U k n m (radiusBits b) + 16*(radiusBits b+1)

theorem read_recovery (h : Raw b I) (s t : V) (d : Draft (Node V l)) (n : Nat)
    (f : FitsSize ((RouteTable.tab I s t d).network (subdivide I l) (.inl s) (.inl t)) m)
    (u : Size (radiusBits b) R) :
    let z := recoverRead I s t d R n m b
    z.out = (RouteTable.outer I s t d n R).extraWalks ∧
    z.work ≤ readWork I.vertices.length (subdivide I l).vertices.length l n m b := by
  let A := subdivide I l
  let k := A.vertices.length + subdivisionBits b l
  let L := RouteTable.tab I s t d
  let net := L.network A (.inl s) (.inl t)
  have a := refined_tables h l
  have y := a.raw.emitted_arcs (emitted_book A (.inl s) (.inl t) L) f.paths
  obtain ⟨co,e⟩ := read_net y f.arcs
  have interior : Interior k m (radiusBits b) (tables A 0 k)
      (readNet (emitBits A.vertices.length k m) net).out (input (radiusBits b) R) I s t d R :=
    ⟨a,co,f,Holds.of_input u⟩
  obtain ⟨eq,w⟩ := interior.all_pairs n
  exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add e w) _⟩

end Orienteering.Binary
