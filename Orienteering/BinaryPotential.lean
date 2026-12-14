import Orienteering.BinaryFromNetworks

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


def vertex (a y : V) (ps : List (Port V)) (i : Nat) :=
  if i = 0 then a else if i = ps.length+1 then y else
    (ps[i-1]?.getD ⟨a,[]⟩).vertex

omit [DecidableEq V] in
theorem vertex_eq (I : Instance V) (a y : V) (ps : List (Port V)) (i : Nat) :
    vertex a y ps i = (labels I a y ps).vertex i := by
  simp only [labels,atPort,vertex]
  split
  · rfl
  · split <;> rfl

def potential (T : Tables V) (k w : Nat) (s t : V) (ps : List (Port V)) (i j : Nat) :=
  let x := vertex s t ps i
  let y := vertex s t ps j
  let a := lookup k (x,y) T.dist
  let b := lookup k (s,y) T.dist
  let r := rsub (w+1) a.out b.out
  (⟨r.out,a.work+b.work+r.work+32*(ps.length+2)⟩ : Eval _)

def potentialCost (k w m : Nat) :=
  readCost k+readCost k+(addCost (w+1)+2)+32*(m+2)

theorem Data.potential_holds (h : Data k T I B) (s t : V) (ps : List (Port V))
    (i j : Nat) (e : k+k+1 ≤ w) :
    Holds (k+k+1) (potential T k w s t ps i j).out
      (RouteTable.potential I s (labels I s t ps) i j) := by
  simp only [potential,vertex_eq I,RouteTable.potential]
  exact (h.dist_holds _ _).sub (h.dist_holds _ _) e

theorem Data.potential_work (h : Data k T I B) (s t : V)
    (i j w : Nat) (l : ps.length ≤ m) :
    (potential T k w s t ps i j).work ≤ potentialCost k w m := by
  let x := vertex s t ps i
  let y := vertex s t ps j
  have r := rsub_work (w+1) (lookup k (x,y) T.dist).out (lookup k (s,y) T.dist).out
  have v := Nat.add_le_add (h.dist_work x y) (h.dist_work s y)
  exact Nat.add_le_add (Nat.add_le_add v r) (Nat.mul_le_mul_left _ (Nat.add_le_add_right l _))

end Orienteering.Binary
