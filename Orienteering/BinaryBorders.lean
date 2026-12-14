import Orienteering.BinarySides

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


def borderPort (T : Tables V) (k : Nat) (s t : V) (v : Strip.State V) :=
  let a := oldList T k s v
  (⟨Port.mk (Strip.loc s t v) a.out,a.work+4⟩ : Eval _)

def borderList (T : Tables V) (k : Nat) (s t : V) :=
  let u := visit (borderPort T k s t) (stateList T.vertices)
  (⟨u.out,u.work+32*(Strip.space k+1)⟩ : Eval _)

def borderCost (k : Nat) :=
  visitCost (Strip.space k) (visitCost k (leftCost k)+4)+32*(Strip.space k+1)

theorem Data.state_count (h : Data k T I B) :
    (stateList T.vertices).length ≤ Strip.space k := by
  rw [h.vertices]
  exact Nat.le_trans (Strip.states_le I)
    (Nat.add_le_add_left (Nat.mul_le_mul_right 2 (Nat.mul_le_mul h.size h.size)) 2)

theorem Data.border_spec (h : Data k T I B) (s t : V) :
    (borderList T k s t).out = borders I s t ∧ (borderList T k s t).work ≤ borderCost k := by
  have a (v : Strip.State V) (_ : v ∈ stateList T.vertices) :
      (borderPort T k s t v).work ≤ visitCost k (leftCost k)+4 :=
    Nat.add_le_add_right (h.old_spec s v).2 4
  refine ⟨?_,Nat.add_le_add_right (visit_work a h.state_count) _⟩
  have f (v : Strip.State V) := (h.old_spec s v).1
  simp only [borderList,visit_out,borderPort,f,h.vertices]
  rfl

def linkList (vs : List V) (ps : List (Port V)) : List (Proposal V) :=
  let last := (stateList vs).length + ps.length+1
  (pairs vs).map fun z =>
    ⟨address vs last (.before z.1 z.2),address vs last (.after z.1 z.2),.link⟩

def singleList (s t : V) (ps : List (Port V)) :=
  let ids := List.range (ps.length+2)
  ids.flatMap fun i => ids.map fun j => Proposal.mk i j (.walk (vertex s t ps i) [])

theorem linkList_eq (I : Instance V) (ps : List (Port V)) :
    linkList I.vertices ps = passesFor I ps := by
  simp only [linkList,address_eq I ps]
  rfl

omit [DecidableEq V] in
theorem singleList_eq (I : Instance V) (s t : V) (ps : List (Port V)) :
    singleList s t ps = singles I s t ps := by
  simp only [singleList,vertex_eq I,singles]

end Orienteering.Binary
