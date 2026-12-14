import Orienteering.BinaryMaximum

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {i₀ : Fin m} {v₁ v₂ : Node V m}
    {xs ys : List V}
open Prune.Trim (gap)

variable {X : Type} {f : X → Eval Fraction} {g : X → Rat}


def keyed (f : X → Eval Fraction) (x : X) :=
  let y := f x
  (⟨(x,y.out),y.work+2⟩ : Eval _)

def matrix (vs : List V) (d : V → V → Eval Fraction) (p : V → Eval Fraction) :=
  let us := pairs vs
  let a := visit (keyed fun z : V × V => d z.1 z.2) us
  let b := visit (keyed p) vs
  (⟨Tables.mk vs a.out b.out zero,a.work+b.work+16*(us.length+vs.length+1)⟩ : Eval _)

def matrixCost (n b c : Nat) :=
  visitCost (n*n) (b+2) + visitCost n (c+2) + 16*(n*n+n+1)

variable {dist : V → V → Eval Fraction} {pay : V → Eval Fraction}

omit [DecidableEq V] in
theorem matrix_work (vs : List V) (a : ∀ x y, (dist x y).work ≤ b)
    (f : ∀ x, (pay x).work ≤ c) :
    (matrix vs dist pay).work ≤ matrixCost vs.length b c := by
  have e : (pairs vs).length = vs.length*vs.length := pair_count ..
  have u (z : V × V) (_ : z ∈ pairs vs) :
      (keyed (fun t : V × V => dist t.1 t.2) z).work ≤ b+2 :=
    Nat.add_le_add_right (a z.1 z.2) 2
  have v (x : V) (_ : x ∈ vs) : (keyed pay x).work ≤ c+2 := Nat.add_le_add_right (f x) _
  simp only [matrix,e]
  exact Nat.add_le_add_right (Nat.add_le_add (visit_work u (Nat.le_of_eq e))
    (visit_work v (Nat.le_refl _))) _

theorem matrix_data (u : I.vertices.length ≤ k) (raw : Raw k I)
    (a : ∀ x y, Represents (dist x y).out (I.d x y))
    (f : ∀ x, Represents (pay x).out (I.w x)) :
    Data k (matrix I.vertices dist pay).out I 0 := by
  refine ⟨u,raw,Size.zero _,rfl,?_,?_,?_,?_,zero_rep⟩
  · simp only [matrix,visit_out,List.length_map,pairs,pair_count]
    exact Nat.mul_le_mul u u
  · simp only [matrix,visit_out,List.length_map,u]
  · intro x y
    have e : (x,y) ∈ pairs I.vertices := List.mem_flatMap.mpr
      ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩
    simp only [matrix,visit_out,keyed,lookup_map _ _ e]
    exact a x y
  · intro x
    simp only [matrix,visit_out,keyed,lookup_map _ _ (I.complete x)]
    exact f x

end Orienteering.Binary
