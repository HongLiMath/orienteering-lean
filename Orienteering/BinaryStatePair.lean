import Orienteering.BinaryAddresses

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


structure Interior (k m c : Nat) (J : Tables (Node V l)) (Z : Net (Node V l)) (p : Fraction)
    (I : Instance V) (s t : V) (d : Draft (Node V l)) (R : Rat) : Prop where
  data : Data k J (subdivide I l) 0
  copy : NetworkCopy (emitBits (subdivide I l).vertices.length k m) Z
    ((RouteTable.tab I s t d).network (subdivide I l) (.inl s) (.inl t))
  size : FitsSize ((RouteTable.tab I s t d).network (subdivide I l) (.inl s) (.inl t)) m
  radius : Holds c p R

def forPair (vs : List V) (J : Tables (Node V l)) (k n m c : Nat) (s t : V)
    (ps : List (Port (Node V l))) (Z : Net (Node V l)) (p : Fraction)
    (lo hi : Strip.State V) :=
  let i := address J.vertices Z.sink (RouteTable.up l lo)
  let j := address J.vertices Z.sink (RouteTable.up l hi)
  let w := solveInner J k n m c s t ps Z i j p
  let last := (stateList vs).length+1
  let u := address vs last lo
  let v := address vs last hi
  let y := Strip.loc s t hi
  let out := w.out.map fun z => Proposal.mk u v (.walk y z)
  let fee := 80*(k+1)*(Strip.space vs.length + Strip.space J.vertices.length + m + 1)
  (⟨out,w.work+8*(w.out.length+1)+fee⟩ : Eval _)

def pairCost (N U k n m c : Nat) :=
  solveInnerCost U k n m c + 8*(Program.columns n+1+1) +
    80*(k+1)*(Strip.space N + Strip.space U + m + 1)

theorem Interior.pair (h : Interior k m c J Z₀ p I s t₁ d R) (lo hi : Strip.State V) (n : Nat) :
    let z := forPair I.vertices J k n m c s t₁ (RouteTable.tab I s t₁ d).ports Z₀ p lo hi
    z.out = (RouteTable.recovered I s t₁ d n R lo hi).map (fun w =>
      Proposal.mk (index I [] lo) (index I [] hi) (.walk (Strip.loc s t₁ hi) w)) ∧
    z.work ≤ Binary.pairCost I.vertices.length (subdivide I l).vertices.length k n m c ∧
    z.out.length ≤ Program.columns n + 1 := by
  let A := subdivide I l
  have le (v : Strip.State V) : portId A d (RouteTable.up l v) ≤ m :=
    Nat.le_trans (portId_valid A d (.inl s) (.inl t₁) _) h.size.sink
  obtain ⟨e,w⟩ := h.data.walks h.copy h.size (le lo) (le hi) n h.radius
  have q := Nat.le_trans (Nat.le_of_eq (congrArg List.length e)) (RouteTable.walk_count ..)
  have id (v : Strip.State V) :
      address J.vertices Z₀.sink (RouteTable.up l v) = portId A d (RouteTable.up l v) := by
    rw [h.copy.sink,h.data.vertices]
    exact address_net A d (.inl s) (.inl t₁) _
  have od (v : Strip.State V) :
      address I.vertices ((stateList I.vertices).length+1) v = index I [] v :=
    address_eq I [] v
  simp only [forPair,id,od,List.length_map]
  refine ⟨?_,?_,q⟩
  · rw [e]; rfl
  · rw [show J.vertices.length = A.vertices.length from congrArg List.length h.data.vertices]
    exact Nat.add_le_add_right (Nat.add_le_add w (Nat.mul_le_mul_left 8 (Nat.succ_le_succ q))) _

end Orienteering.Binary
