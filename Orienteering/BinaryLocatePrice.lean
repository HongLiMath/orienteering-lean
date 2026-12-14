import Orienteering.BinaryPriceSearch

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

def selectEnd (T : Tables V) (k b l : Nat) (flags : List V) (q : Fraction) (e : Param.Test V)
    (a : Span) :=
  let z := inner l a
  let r := ask T k b (innerBits l) flags q e z.out.1
  (⟨if r.out then a.low else a.high,z.work+r.work+6⟩ : Eval _)

def selectCost (k b l : Nat) := innerCost l+askCost k b (innerBits l)+6

theorem Bounds.select_spec (a : Bounds l a₀ v₀) (h : Data k T I B) (d : Flags k flags A)
    (tc : Holds b q t) (e : Param.Test V) :
    let z := selectEnd T k b l flags q e a₀
    Holds l z.out (if Param.ask I A t e (Param.firstPoint v₀) then v₀.low else v₀.high) ∧
    z.work ≤ selectCost k b l := by
  obtain ⟨u,_,c⟩ := a.inner_spec
  obtain ⟨eq,m⟩ := ask_spec h d tc e u
  simp only [selectEnd,eq]
  constructor
  · split
    · exact a.low
    · exact a.high
  · exact Nat.add_le_add_right (Nat.add_le_add c m) _

def locate (T : Tables V) (k b l : Nat) (flags : List V) (q : Fraction) (e : Param.Test V)
    (p : Fraction) :=
  let a := search T k b l flags q e ⟨zero,p⟩ (3*T.vertices.length)
  let r := selectEnd T k b l flags q e a.out
  (⟨r.out,a.work+r.work+8*(k+1)⟩ : Eval _)

def locateCost (k b l : Nat) := searchCost k b l (3*k)+selectCost k b l+8*(k+1)

theorem locate_spec (h : Data k T I B) (d : Flags k flags A)
    (tc : Holds b q t) (hi : Holds j p x)
    (good : Param.Brackets (Param.ask I A t e₀) ⟨0,x⟩) :
    let l := searchBits k b j
    let z := locate T k b l flags q e₀ p
    let v := Param.search I A t (Param.ask I A t e₀) ⟨0,x⟩ (3*I.vertices.length)
    Holds l z.out (if Param.ask I A t e₀ (Param.firstPoint v) then v.low else v.high) ∧
    z.work ≤ locateCost k b l := by
  have s : Bounds (searchBits k b j) ⟨zero,p⟩ ⟨0,x⟩ :=
    ⟨Holds.zero _,hi.mono (Nat.le_add_right ..)⟩
  have len := Nat.mul_le_mul_left 3 h.size
  obtain ⟨v,c⟩ := s.search_spec h d tc good len
  obtain ⟨u,r⟩ := v.select_spec h d tc e₀
  have m := Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 4)
  simp only [locate,h.vertices]
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add m r) _⟩

end Forest

end Orienteering.Binary
