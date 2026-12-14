import Orienteering.BinaryOffer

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


def assemble (T : Tables V) (k n m : Nat) (s t : V) (ps : List (Port V))
    (offs : List (Proposal V)) :=
  let L := stateLabels T.vertices s t ps
  let sink := ps.length+1
  let a := keepIf (nested k L sink) offs
  let b := visit (offer T k (walkWidth k m) n s L) a.out
  (⟨Net.mk sink b.out,a.work+b.work+8*(n+1)⟩ : Eval _)

def assembleCost (k n m H : Nat) :=
  visitCost H (nestedCost k n) + visitCost H (offerCost k (walkWidth k m) n m) + 8*(n+1)

theorem Data.assemble_spec (h : Data k T I B) (s t : V) (a : Card I book n H m) :
    let out := assemble T k n m s t book.ports book.all
    NetworkCopy (emitBits I.vertices.length k m) out.out (book.network I s t) ∧
    out.work ≤ assembleCost k n m H := by
  let L := labels I s t book.ports
  let last := book.ports.length+1
  let ys := book.all.filter (admissible L last)
  let f := offer T k (walkWidth k m) n s L
  have l : last ≤ n := Nat.le_trans (Nat.le_succ _) a.ports
  have pl : ∀ i, (L.past i).length ≤ k := past_size a.past h.size s t
  have sel := (test_work (F := nested k L last)
    (fun o _ => nested_work pl l o) a.num).1
  have len : ys.length ≤ H := Nat.le_trans (List.length_filter_le ..) a.num
  have bound (o : Proposal V) (u : o ∈ ys) := a.volume o (List.mem_filter.mp u).1
  have co := visit_same (Q := Labelled (emitBits I.vertices.length k m)) (f := f)
    (g := emitAt I s L) (xs := ys)
    (fun o z => h.offer_correct s L n (bound o z) (Nat.le_refl _))
  have v := visit_work (f := f) (fun o z => h.offer_work s _ n pl (bound o z)) len
  simp only [assemble,h.labels_eq,keep_eq (nested_eq k _ _)]
  exact ⟨⟨rfl,co⟩,Nat.add_le_add_right (Nat.add_le_add sel v) _⟩

end Orienteering.Binary
