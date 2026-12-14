import Orienteering.BinaryNarrow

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

def probePair (T : Tables V) (k b l : Nat) (flags : List V) (q : Fraction)
    (a : Span) (n : Nat) :=
  let j := innerBits l
  let w := capacity k b j (3*k)
  let r := inner l a
  let d := execute T k b j (3*k) flags q n r.out.1
  let e := execute T k b j (3*k) flags q n r.out.2
  let xs := intercepts T k w j r.out.1 r.out.2 d.out e.out
  (⟨xs.out,r.work+d.work+e.work+xs.work+12⟩ : Eval _)

def probeCost (k b l : Nat) :=
  let j := innerBits l
  let w := capacity k b j (3*k)
  let t := executeCost k b j (3*k)
  innerCost l+t+t+interceptCost k w j+12

def roots (I : Instance V) (A : V → Bool) (t : Rat) (v : Param.Range) (n : Nat) :=
  Param.intercepts I v (Param.execute I A t n (Param.firstPoint v))
    (Param.execute I A t n (Param.secondPoint v))

theorem Bounds.probe_spec (a : Bounds l a₀ v₀) (h : Data k T I B) (d : Flags k flags A)
    (tc : Holds b q t) (le : n ≤ 3*k) :
    Paired Represents (probePair T k b l flags q a₀ n).out (roots I A t v₀ n) ∧
    (probePair T k b l flags q a₀ n).work ≤ probeCost k b l := by
  obtain ⟨x,y,c⟩ := a.inner_spec
  obtain ⟨p₀,c₀⟩ := execute_spec h d tc x le
  obtain ⟨p₁,c₁⟩ := execute_spec h d tc y le
  obtain ⟨v,m⟩ := intercepts_spec p₀ p₁ h x y
  simp only [probePair,probeCost]
  exact ⟨v,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add c c₀) c₁) m) _⟩

def refine (T : Tables V) (k b l : Nat) (flags : List V) (q : Fraction) (e : Param.Test V)
    (a : Span) (n : Nat) :=
  let xs := probePair T k b l flags q a n
  let z := narrow l (ask T k b l flags q e) a xs.out
  (⟨z.out,xs.work+z.work+6⟩ : Eval _)

def refineCost (k b l : Nat) :=
  let s := Param.termCount k
  probeCost k b l+narrowCost l (askCost k b l) (s*s)+6

theorem Bounds.refine_spec (a : Bounds l a₀ v₀) (h : Data k T I B) (d : Flags k flags A)
    (tc : Holds b q t) (e : Param.Test V) (le : n ≤ 3*k)
    (fit : ∀ x ∈ roots I A t v₀ n, Size l x) :
    let z := refine T k b l flags q e a₀ n
    Bounds l z.out (Param.refineRange I (Param.ask I A t e) v₀ (Param.execute I A t n)) ∧
    z.work ≤ refineCost k b l := by
  obtain ⟨xs,c⟩ := a.probe_spec h d tc le
  have ans : Answers l (askCost k b l) (ask T k b l flags q e) (Param.ask I A t e) :=
    ⟨fun _ _ u => ask_spec h d tc e u⟩
  obtain ⟨v,m⟩ := a.narrow_spec ans (hold_list xs fit) (Param.comparisons h.size v₀ _ _)
  exact ⟨v,Nat.add_le_add_right (Nat.add_le_add c m) 6⟩

end Forest

end Orienteering.Binary
