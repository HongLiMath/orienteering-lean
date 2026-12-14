import Orienteering.BinaryLocatePrice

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

def switch (T : Tables V) (k b j : Nat) (flags : List V) (q : Fraction) (e : Param.Test V)
    (p : Fraction) :=
  let a := ask T k b j flags q e zero
  let z := ask T k b j flags q e p
  if a.out || !z.out then (⟨zero,a.work+z.work+8⟩ : Eval _)
  else
    let v := locate T k b (searchBits k b j) flags q e p
    ⟨v.out,a.work+z.work+v.work+12⟩

def switchCost (k b j : Nat) :=
  askCost k b j+askCost k b j+locateCost k b (searchBits k b j)+12

theorem switch_spec (h : Data k T I B) (d : Flags k flags A) (tc : Holds b q t)
    (hi : Holds j p x) (pos : 0 ≤ x) (e : Param.Test V) :
    Holds (searchBits k b j) (switch T k b j flags q e p).out (Param.switch I A t e x) ∧
    (switch T k b j flags q e p).work ≤ switchCost k b j := by
  obtain ⟨u,c⟩ := ask_spec h d tc e (Holds.zero j)
  obtain ⟨v,m⟩ := ask_spec h d tc e hi
  have w := Nat.add_le_add c m
  simp only [switch,Param.switch,u,v]
  split
  · refine ⟨Holds.zero _,?_⟩
    simp only [switchCost]
    omega
  next no =>
    simp at no
    have good : Param.Brackets (Param.ask I A t e) ⟨0,x⟩ := by
      refine ⟨?_,no.1,no.2⟩
      have ne : (0 : Rat) ≠ x := by intro eq; rw [← eq] at no; grind
      exact Rat.lt_of_le_of_ne pos ne
    obtain ⟨p₀,r⟩ := locate_spec h d tc hi good
    exact ⟨p₀,Nat.add_le_add_right (Nat.add_le_add w r) 12⟩

end Forest

end Orienteering.Binary
