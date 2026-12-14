import Orienteering.BinaryCrossing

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

def deltaBits (k w : Nat) := bidBits k w+bidBits k w+1

def delta (T : Tables V) (k w : Nat) (z : Clock V) (i j : Term V) :=
  let u := evalTerm T k w z i
  let v := evalTerm T k w z j
  let d := rsub (deltaBits k w+1) u.out v.out
  (⟨d.out,u.work+v.work+d.work+6⟩ : Eval _)

def deltaCost (k w : Nat) := termCost k w+termCost k w+(addCost (deltaBits k w+1)+2)+6

theorem FitsClock.delta_spec (a : FitsClock I w z c₀) (h : Data k T I B) (i j : Term V) :
    Holds (deltaBits k w) (delta T k w z i j).out
      (Param.evalTerm I c₀ i-Param.evalTerm I c₀ j) ∧
    (delta T k w z i j).work ≤ deltaCost k w := by
  simp only [delta,deltaCost]
  have c := Nat.add_le_add (a.term_work h i) (a.term_work h j)
  exact ⟨(a.eval_term h i).sub (a.eval_term h j) (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add c (rsub_work ..)) _⟩

def crossing (T : Tables V) (k w l : Nat) (x y : Fraction) (z z' : Clock V) (i j : Term V) :=
  let u := delta T k w z i j
  let v := delta T k w z' i j
  let d := root l (deltaBits k w) x y u.out v.out
  (⟨d.out,u.work+v.work+d.work+6⟩ : Eval _)

def crossingCost (k w l : Nat) := deltaCost k w+deltaCost k w+rootCost l (deltaBits k w)+6

def point (I : Instance V) (x y : Rat) (c d : Cursor V) (i j : Term V) :=
  Param.root x y (Param.evalTerm I c i-Param.evalTerm I c j)
    (Param.evalTerm I d i-Param.evalTerm I d j)

theorem crossing_spec (a : FitsClock I w z c₀) (d : FitsClock I w z' c₁) (h : Data k T I B)
    (u : Holds l p x) (v : Holds l q y) (i j : Term V) :
    Represents (crossing T k w l p q z z' i j).out (point I x y c₀ c₁ i j) ∧
    (crossing T k w l p q z z' i j).work ≤ crossingCost k w l := by
  obtain ⟨g,s⟩ := a.delta_spec h i j
  obtain ⟨t,r⟩ := d.delta_spec h i j
  simp only [crossing,crossingCost]
  exact ⟨root_rep u v g t,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add s r) (root_work ..)) _⟩

end Forest

end Orienteering.Binary
