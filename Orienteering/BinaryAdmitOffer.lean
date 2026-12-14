import Orienteering.BinaryCredit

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


def portOf (vs : List V) (s t : V) (ps : List (Port V)) (i : Nat) : Port V :=
  if i = 0 then ⟨s,[]⟩ else if i = ps.length+1 then ⟨t,vs⟩
  else ps[i-1]?.getD ⟨s,[]⟩

def stateLabels (vs : List V) (s t : V) (ps : List (Port V)) : DP.Labels V :=
  ⟨fun i => (portOf vs s t ps i).vertex,fun i => (portOf vs s t ps i).past⟩

theorem Data.labels_eq (h : Data k T I B) (s t : V) (ps : List (Port V)) :
    stateLabels T.vertices s t ps = labels I s t ps := by
  rw [h.vertices]; rfl

def nested (k : Nat) (L : DP.Labels V) (sink : Nat) (o : Proposal V) :=
  let z := allTrue (inList k (L.past o.dst)) (L.past o.src)
  (⟨decide (o.dst ≤ sink) && z.out,z.work+32*(sink+1)⟩ : Eval _)

theorem nested_eq (k : Nat) (L : DP.Labels V) (sink : Nat) (o : Proposal V) :
    (nested k L sink o).out = admissible L sink o := by
  simp only [nested,all_eq (inList_eq k _),admissible]

def nestedCost (k n : Nat) := visitCost k (findCost k) + 32*(n+1)

omit [DecidableEq V] in
theorem past_size (h : ∀ p ∈ ps, p.past.length ≤ I.vertices.length)
    (l : I.vertices.length ≤ k) (s t : V) (i : Nat) :
    ((labels I s t ps).past i).length ≤ k := Nat.le_trans (past_bound h s t i) l

theorem nested_work (h : ∀ i, (L.past i).length ≤ k)
    (l : j ≤ n) (o : Proposal V) : (nested k L j o).work ≤ nestedCost k n := by
  have a := test_work (F := inList k (L.past o.dst))
    (fun x _ => inList_work x (h o.dst)) (h o.src)
  exact Nat.add_le_add a.2 (Nat.mul_le_mul_left _ (Nat.succ_le_succ l))

end Orienteering.Binary
