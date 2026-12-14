import Orienteering.BinaryPreparePoly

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


def outerNet (T : Tables V) (k n m : Nat) (s t : V) (walks : List (Proposal V)) :=
  let N := T.vertices.length
  let w := prepareNet T k (Strip.space N+2) (outsideRows N n) (pathSize (m+2) n) s t [] walks []
  (⟨w.out.2,w.work+4*(k+1)⟩ : Eval _)

def outerNetCost (N k n m : Nat) :=
  prepareCost k (Strip.space N+2) (outsideRows N n) (pathSize (m+2) n) + 4*(k+1)

theorem Data.outer_net (h : Data k T I B) {s t : V}
    (a : FitsSize ((RouteTable.tab I s t d).network (subdivide I l) (.inl s) (.inl t)) m)
    (n : Nat) (R : Rat) :
    let y := RouteTable.outer I s t d n R
    let z := outerNet T k n m s t y.extraWalks
    NetworkCopy (emitBits I.vertices.length k (outerCap I.vertices.length n m))
      z.out ((y.makeBook I s t).network I s t) ∧
    z.work ≤ outerNetCost I.vertices.length k n m := by
  let y := RouteTable.outer I s t d n R
  have card := outer_card s t R n a
  have sz := outer_size s t R n a
  have e : [] = emitted (y.makeBook I s t) := rfl
  have f := h.prepare_copy (d := y) card e sz
  have c := (h.prepare_spec (d := y) s t card e).2.2
  simp only [outerNet,h.vertices]
  exact ⟨f,Nat.add_le_add_right c _⟩

def bridge (T : Tables V) (J : Tables (Node V l)) (k b c n m : Nat)
    (s t : V) (ps : List (Port (Node V l))) (Z : Net (Node V l)) (p : Fraction) :=
  let u := recoverAll T.vertices J b n m c s t ps Z p
  let z := outerNet T k n m s t u.out
  (⟨z.out,u.work+z.work+6⟩ : Eval _)

def bridgeCost (N U k b c n m : Nat) :=
  allCost N U b n m c + outerNetCost N k n m + 6

theorem Interior.bridge_spec (h : Interior b m c J Z₀ p I s t₁ d R)
    (a : Data k T I B) (n : Nat) :
    let y := RouteTable.outer I s t₁ d n R
    let z := bridge T J k b c n m s t₁ (RouteTable.tab I s t₁ d).ports Z₀ p
    NetworkCopy (emitBits I.vertices.length k (outerCap I.vertices.length n m))
      z.out ((y.makeBook I s t₁).network I s t₁) ∧
    z.work ≤ bridgeCost I.vertices.length (subdivide I l).vertices.length k b c n m := by
  obtain ⟨e,u⟩ := h.all_pairs n
  obtain ⟨f,v⟩ := a.outer_net h.size n R
  simp only [bridge,a.vertices,e]
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add u v) 6⟩

end Orienteering.Binary
