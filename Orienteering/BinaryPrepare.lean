import Orienteering.BinaryBorders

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

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}

variable {X : Type} {F : X → Eval Bool} {G : X → Bool} {us : List X}

variable {d : Draft V} {more : List (Proposal V)}


/-- The first term allows a linear search through all ordered states
for each endpoint of a link. The second pays for all address pairs,
including the scans to find their vertices. The last pays for appends. -/
def fixedCost (k n H : Nat) :=
  64*(k+1)*(k*k+1)*(Strip.space k+n+1) + 32*(n*n+1)*(n+1)+16*(H+1)

def prepareNet (T : Tables V) (k n H m : Nat) (s t : V)
    (ps : List (Port V)) (os more : List (Proposal V)) :=
  let z := borderList T k s t
  let ports := z.out ++ ps
  let fixed := linkList T.vertices ps ++ singleList s t ports ++ os
  let r := assemble T k n m s t ports (fixed++more)
  (⟨(ports,r.out),z.work+fixedCost k n H+r.work+8⟩ : Eval _)

def prepareCost (k n H m : Nat) :=
  borderCost k + fixedCost k n H + assembleCost k n m H + 8

theorem Data.prepare_spec (h : Data k T I B) (s t : V)
    (a : Card I (d.makeBook I s t) n H m) (e : more = emitted (d.makeBook I s t)) :
    let z := prepareNet T k n H m s t d.extraPorts d.extraWalks more
    z.out.1 = (d.makeBook I s t).ports ∧
    NetworkCopy (emitBits I.vertices.length k m) z.out.2 ((d.makeBook I s t).network I s t) ∧
    z.work ≤ prepareCost k n H m := by
  obtain ⟨first,cost⟩ := h.border_spec s t
  obtain ⟨last,c⟩ := h.assemble_spec s t a
  simp only [prepareNet,first,h.vertices,linkList_eq,singleList_eq I,e]
  exact ⟨rfl,last,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right cost _) c) _⟩

theorem Data.prepare_copy (h : Data k T I B) {s t : V}
    (a : Card I (d.makeBook I s t) n H m) (e : more = emitted (d.makeBook I s t))
    (fit : FitsSize ((d.makeBook I s t).network I s t) K) :
    let z := prepareNet T k n H m s t d.extraPorts d.extraWalks more
    NetworkCopy (emitBits I.vertices.length k K) z.out.2 ((d.makeBook I s t).network I s t) :=
  (h.prepare_spec s t a e).2.1.change (h.raw.emitted_arcs (emitted_book I s t _) fit.paths)

end Orienteering.Binary
