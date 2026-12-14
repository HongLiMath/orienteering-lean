import Orienteering.BinaryPairTerms

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}

open Growth.Param (Cursor Term)
variable {c₀ : Cursor V}

variable {z : Clock V}
variable {z' : Clock V} {c₁ : Cursor V} {ts : List (Term V)} {e₀ : Param.Test V}
variable {a₀ : Span} {v₀ : Param.Range}
    {p₁ p₂ p₃ p₄ : Fraction} {x₁ x₂ x₃ x₄ : Rat} {rs : List Fraction} {xs : List Rat}

def terms (vs : List V) : List (Term V) :=
  .zero :: .clock :: (vs.map Term.cash ++ vs.flatMap
    (fun x => vs.flatMap fun y => [.gap x y,.halfGap x y]))

def intercepts (T : Tables V) (k w l : Nat) (x y : Fraction) (z z' : Clock V) :=
  let es := terms T.vertices
  let a := many (fun i => visit (crossing T k w l x y z z' i) es) es
  (⟨a.out,a.work+24*(es.length+1)⟩ : Eval _)

def interceptCost (k w l : Nat) :=
  let n := Param.termCount k
  manyCost n (visitCost n (crossingCost k w l)) n+24*(n+1)

theorem intercepts_spec (a : FitsClock I w z c₀) (d : FitsClock I w z' c₁)
    (h : Data k T I B) (u : Holds l p (Param.firstPoint v₀))
    (v : Holds l q (Param.secondPoint v₀)) :
    Paired Represents (intercepts T k w l p q z z').out (Param.intercepts I v₀ c₀ c₁) ∧
    (intercepts T k w l p q z z').work ≤ interceptCost k w l := by
  let es := Param.allTerms I
  let n := Param.termCount k
  let f := fun i => visit (crossing T k w l p q z z' i) es
  let g := fun i => es.map (point I (Param.firstPoint v₀) (Param.secondPoint v₀) c₀ c₁ i)
  have len : es.length ≤ n := Param.term_count h.size
  have rows : ∀ i ∈ es, Paired Represents (f i).out (g i) ∧
      (f i).work ≤ visitCost n (crossingCost k w l) ∧ (g i).length ≤ n := by
    intro i _
    exact ⟨visit_same (fun j _ => (crossing_spec a d h u v i j).1),
      visit_work (fun j _ => (crossing_spec a d h u v i j).2) len,
      Nat.le_trans (Nat.le_of_eq (List.length_map ..)) len⟩
  obtain ⟨e,c,_⟩ := many_spec rows
  have m := Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
  simp only [intercepts,h.vertices]
  exact ⟨e,Nat.add_le_add m (Nat.mul_le_mul_left 24 (Nat.succ_le_succ len))⟩

theorem hold_list (a : Paired Represents rs xs) (d : ∀ x ∈ xs, Size l x) :
    Paired (Holds l) rs xs := by
  induction a with
  | nil => exact .nil
  | cons p _ ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp d
    exact .cons ⟨p,u⟩ (ih v)

end Forest

end Orienteering.Binary
