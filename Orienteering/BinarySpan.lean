import Orienteering.BinaryEvalTerm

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

structure Span where
  low : Fraction
  high : Fraction

structure Bounds (l : Nat) (u : Span) (v : Param.Range) : Prop where
  low : Holds l u.low v.low
  high : Holds l u.high v.high

variable {a₀ : Span} {v₀ : Param.Range}

def middle (b c : Nat) (x y : Fraction) :=
  let a := radd (b+c+1+1) x y
  let d := half (b+c+1) a.out
  (⟨d.out,a.work+d.work+4⟩ : Eval _)

def midCost (b c : Nat) := addCost (b+c+1+1)+cost (b+c+1+1+1)+4

theorem middle_spec (a : Holds b p x) (d : Holds c q y) :
    Holds (b+c+2) (middle b c p q).out ((x+y)/2) ∧
    (middle b c p q).work ≤ midCost b c := by
  have l := a.add d (Nat.le_refl _)
  simp only [middle,midCost]
  exact ⟨half_holds l,Nat.add_le_add_right (Nat.add_le_add (radd_work ..) (half_work ..)) 4⟩

def inner (l : Nat) (a : Span) :=
  let x := middle l l a.low a.high
  let y := middle (l+l+2) l x.out a.high
  (⟨(x.out,y.out),x.work+y.work+4⟩ : Eval _)

def innerCost (l : Nat) := midCost l l + midCost (l+l+2) l+4

def innerBits (l : Nat) := 3*l+4

theorem Bounds.inner_spec (u : Bounds l a₀ v₀) :
    let r := inner l a₀
    Holds (innerBits l) r.out.1 (Param.firstPoint v₀) ∧
    Holds (innerBits l) r.out.2 (Param.secondPoint v₀) ∧ r.work ≤ innerCost l := by
  obtain ⟨a,c⟩ := middle_spec u.low u.high
  obtain ⟨d,m⟩ := middle_spec a u.high
  simp only [inner,innerCost]
  exact ⟨a.mono (by unfold innerBits; omega),d.mono (by unfold innerBits; omega),
    Nat.add_le_add_right (Nat.add_le_add c m) 4⟩

end Forest

end Orienteering.Binary
