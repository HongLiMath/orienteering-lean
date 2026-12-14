import Orienteering.BinaryInnerRows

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


def bookWidth (N k n m c : Nat) :=
  let z := shiftedBits k (emitBits N k m)
  z + compiledBits z n m + (Program.columns n + tickBits n c)

def bookRows (T : Tables V) (k n m c : Nat) (s t : V) (ps : List (Port V))
    (Z : Net V) (i j : Nat) (p : Fraction) :=
  innerRows T k (bookWidth T.vertices.length k n m c) s t ps Z i j n p

def bookCost (N k n m c : Nat) :=
  innerRowsCost k (bookWidth N k n m c) n m + 4*(k+1)

theorem Data.book_rows (h : Data k T I B) {s t : V}
    (a : NetworkCopy (emitBits I.vertices.length k m) Z (book.network I s t))
    (f : FitsSize (book.network I s t) m) (x : i ≤ m) (y : j ≤ m)
    (n : Nat) (u : Holds c p R) :
    let r := bookRows T k n m c s t book.ports Z i j p
    let L := book.states I s t
    r.out.map Row.path = (RouteTable.rows I s L (book.network I s t) i j n R).map DP.Entry.path ∧
    r.work + 4*(k+1) ≤ bookCost I.vertices.length k n m c := by
  have len : book.ports.length ≤ m := Nat.le_trans (Nat.le_succ _) f.sink
  let b := shiftedBits k (emitBits I.vertices.length k m)
  let w := bookWidth I.vertices.length k n m c
  have l : b ≤ w := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  have lim : Program.columns n + tickBits n c ≤ w := Nat.le_add_left ..
  have cap : compiledBits b n m ≤ w := Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
  have d := (h.raw.between s (labels I s t book.ports) t book f i j n R).mono cap
  obtain ⟨e,r⟩ := h.inner_rows s t a f len x y l u lim d
  simp only [bookRows,h.vertices]
  exact ⟨e,Nat.add_le_add_right r _⟩

end Orienteering.Binary
