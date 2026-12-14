import Orienteering.BinaryOuterNet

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


def fromOffers (T : Tables V) (J : Tables (Node V l)) (k b c n m P H M : Nat)
    (s t : V) (ps : List (Port (Node V l))) (os extra : List (Proposal (Node V l))) (p : Fraction) :=
  let u := prepareNet J b P H M (.inl s) (.inl t) ps os extra
  let z := bridge T J k b c n m s t u.out.1 u.out.2 p
  (⟨z.out,u.work+z.work+8⟩ : Eval _)

def fromOffersCost (N U k b c n m P H M : Nat) :=
  prepareCost b P H M + bridgeCost N U k b c n m + 8

theorem Data.from_offers (a : Data k T I B) {s t : V}
    (h : Data b J (subdivide I l) 0)
    (f : FitsSize ((RouteTable.tab I s t d).network (subdivide I l) (.inl s) (.inl t)) m)
    (v : Card (subdivide I l) (RouteTable.tab I s t d) P H M)
    (n : Nat) (hp : Holds c p R) (eq : extra = emitted (RouteTable.tab I s t d)) :
    let y := RouteTable.outer I s t d n R
    let z := fromOffers T J k b c n m P H M s t d.extraPorts d.extraWalks extra p
    NetworkCopy (emitBits I.vertices.length k (outerCap I.vertices.length n m))
      z.out ((y.makeBook I s t).network I s t) ∧
    z.work ≤ fromOffersCost I.vertices.length (subdivide I l).vertices.length k b c n m P H M := by
  let u := prepareNet J b P H M (.inl s) (.inl t) d.extraPorts d.extraWalks extra
  have ready : Interior b m c J u.out.2 p I s t d R :=
    ⟨h,h.prepare_copy (d := d) v eq f,f,hp⟩
  obtain ⟨e,_,w⟩ := h.prepare_spec (d := d) (.inl s) (.inl t) v eq
  obtain ⟨q,j⟩ := ready.bridge_spec a n
  simp only [fromOffers,e]
  exact ⟨q,Nat.add_le_add_right (Nat.add_le_add w j) 8⟩

end Orienteering.Binary
