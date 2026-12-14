import Orienteering.BinaryRestore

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


def solveInner (J : Tables (Node V l)) (k n m c : Nat) (s t : V)
    (ps : List (Port (Node V l))) (Z : Net (Node V l)) (i j : Nat) (p : Fraction) :=
  let u := bookRows J k n m c (.inl s) (.inl t) ps Z i j p
  let v := project u.out
  (⟨v.out,u.work+4*(k+1)+v.work+6⟩ : Eval _)

def solveInnerCost (N k n m c : Nat) :=
  bookCost N k n m c + projectCost n m + 6

theorem Data.walks {s t : V} (h : Data k J (subdivide I l) B)
    (a : NetworkCopy (emitBits (subdivide I l).vertices.length k m) Z₀
      (z₀.network (subdivide I l) (.inl s) (.inl t)))
    (f : FitsSize (z₀.network (subdivide I l) (.inl s) (.inl t)) m)
    (x : i ≤ m) (y : j ≤ m) (n : Nat) (u : Holds c p R) :
    let r := solveInner J k n m c s t z₀.ports Z₀ i j p
    let L := z₀.states (subdivide I l) (.inl s) (.inl t)
    let N := z₀.network (subdivide I l) (.inl s) (.inl t)
    r.out = RouteTable.originalWalks I s L N i j n R ∧
    r.work ≤ solveInnerCost (subdivide I l).vertices.length k n m c := by
  obtain ⟨eq,first⟩ := h.book_rows a f x y n u
  obtain ⟨ok,second⟩ := project_spec f eq
  exact ⟨ok,Nat.add_le_add_right (Nat.add_le_add first second) 6⟩

end Orienteering.Binary
