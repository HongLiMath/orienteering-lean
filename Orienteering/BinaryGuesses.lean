import Orienteering.BinaryBlockMap

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}


def scales (T : Tables V) (k w : Nat) (s : V) :=
  let vs := T.vertices
  let z := many (fun x => visit (step T k w s x) vs) vs
  (⟨z.out,z.work+4*(vs.length+1)⟩ : Eval _)

def scalesCost (N k w : Nat) := manyCost N (visitCost N (stepCost k w)) N + 4*(N+1)

theorem Data.scales (h : Data k T I B) (s : V) (l : radiusBits k ≤ n) :
    Paired (Holds (radiusBits k)) (Binary.scales T k n s).out (Grid.guesses I s) ∧
    (Binary.scales T k n s).work ≤ scalesCost I.vertices.length k n := by
  let f := fun x => visit (step T k n s x) I.vertices
  let g := fun x => I.vertices.map (Grid.step I s x)
  let N := I.vertices.length
  have rows : ∀ x ∈ I.vertices, Paired (Holds (radiusBits k)) (f x).out (g x) ∧
      (f x).work ≤ visitCost N (stepCost k n) ∧ (g x).length ≤ N := by
    intro x _
    exact ⟨visit_same (fun y _ => h.step_holds l s x y),
      visit_work (fun y _ => h.step_work n s x y) (Nat.le_refl _),Nat.le_of_eq (List.length_map ..)⟩
  obtain ⟨e,q,_⟩ := many_spec rows
  simp only [Binary.scales,h.vertices]
  exact ⟨e,Nat.add_le_add_right q _⟩

def locate (T : Tables V) (s t : V) : Nat → V
  | 0 => s
  | i+1 => T.vertices[i]?.getD t

theorem Data.locate (h : Data k T I B) (s t : V) (i : Nat) :
    Binary.locate T s t i = Grid.vertex I s t i := by
  cases i <;> simp only [Binary.locate,Grid.vertex,h.vertices]

def single (T : Tables V) (k : Nat) (x : V) := Binary.collect T k [x] T.vertices

theorem Data.single (h : Data k T I B) (l : width k ≤ n) (x : V) :
    Holds n (Binary.single T k x).out (value I [x]) := by
  simp only [Binary.single,h.vertices]
  exact ⟨h.collect_correct _ h.size,(h.prize_size _ h.size).mono l⟩

theorem Data.single_work (h : Data k T I B) (x : V) :
    (Binary.single T k x).work ≤ k*collectStep k+1 := by
  rw [Binary.single,h.vertices]
  exact Nat.le_trans (h.collect_work (xs := [x]) (by simp) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.size) 1)

end Orienteering.Binary
