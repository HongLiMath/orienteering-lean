import Orienteering.BinaryTests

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


def enters (k : Nat) (xs ys : List V) (v : V) :=
  let a := inList k xs v
  let b := inList k ys v
  (⟨(!a.out && b.out),a.work+b.work+3⟩ : Eval _)

theorem enters_eq (k : Nat) (xs ys : List V) (v : V) :
    (enters k xs ys v).out = decide (v ∉ xs ∧ v ∈ ys) := by
  rw [Bool.eq_iff_iff]
  simp only [enters,inList_eq,Bool.and_eq_true,decide_eq_true_eq]
  simp

def newCredit (T : Tables V) (k : Nat) (xs ys vs : List V) :=
  let new := keepIf (enters k xs ys) vs
  let q := Binary.collect T k new.out T.vertices
  (⟨q.out,new.work+q.work+4⟩ : Eval _)

def newCost (k m : Nat) :=
  visitCost m (findCost k+findCost k+3)+listCost k m+4

theorem Data.new_holds (h : Data k T I B) (L : DP.Labels V) (i j : Nat) (vs : List V) :
    Holds ((k+1)*I.vertices.length) (newCredit T k (L.past i) (L.past j) vs).out
      (Orienteering.value I (fresh L i j vs)) := by
  refine ⟨?_,h.raw.value _⟩
  simp only [newCredit,keep_eq (enters_eq k _ _),h.vertices]
  exact h.collect_correct _ h.size

theorem Data.new_work {vs : List V} (h : Data k T I B) (x : xs.length ≤ k) (y : ys.length ≤ k)
    (l : vs.length ≤ m) :
    (newCredit T k xs ys vs).work ≤ newCost k m := by
  have f (v : V) (_ : v ∈ vs) : (enters k xs ys v).work ≤ findCost k+findCost k+3 :=
    Nat.add_le_add_right (Nat.add_le_add (inList_work v x) (inList_work v y)) _
  have a : (keepIf (enters k xs ys) vs).out.length ≤ m := by
    rw [keep_eq (enters_eq k xs ys)]
    exact Nat.le_trans (List.length_filter_le ..) l
  exact Nat.add_le_add_right (Nat.add_le_add (test_work f l).1 (h.list_work a)) _

end Orienteering.Binary
