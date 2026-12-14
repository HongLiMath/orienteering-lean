import Orienteering.BinaryProbePair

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

def searchBits (k b j : Nat) := j+priceBits (inputBits k (k+b)) (3*k)

theorem search_roots (h : Data k T I B) (tc : Holds b q t) (j : Nat)
    (g : Rat → Bool) (good : Param.Brackets g v₀) (A : V → Bool) (le : n ≤ 3*k) :
    let v := Param.search I A t g v₀ n
    ∀ r ∈ roots I A t v n, Size (searchBits k b j) r := by
  obtain ⟨D,d⟩ := (h.raw.mono (Nat.le_add_right k b)).data
    (tc.size.mono (Nat.le_add_left b k))
  have a := d.prefix_bound A good n
  have u := a.intercepts_size d (Param.search_spec I A t good n).1.lt
  intro v r m
  have i := input_mono (b := k+b) h.size
  exact (u r m).mono (by unfold searchBits priceBits crossingBits; omega)

def search (T : Tables V) (k b l : Nat) (flags : List V) (q : Fraction) (e : Param.Test V)
    (a : Span) : Nat → Eval Span
  | 0 => ⟨a,4⟩
  | n+1 =>
    let v := search T k b l flags q e a n
    let z := refine T k b l flags q e v.out n
    ⟨z.out,v.work+z.work+6⟩

def searchCost (k b l n : Nat) := n*(refineCost k b l+6)+4

theorem Bounds.search_spec (a : Bounds (searchBits k b j) a₀ v₀)
    (h : Data k T I B) (d : Flags k flags A) (tc : Holds b q t)
    (good : Param.Brackets (Param.ask I A t e₀) v₀) (le : n ≤ 3*k) :
    let l := searchBits k b j
    let z := search T k b l flags q e₀ a₀ n
    Bounds l z.out (Param.search I A t (Param.ask I A t e₀) v₀ n) ∧
    z.work ≤ searchCost k b l n := by
  induction n with
  | zero => exact ⟨a,by simp [search,searchCost]⟩
  | succ n ih =>
    have r := Nat.le_of_succ_le le
    obtain ⟨v,m⟩ := ih r
    obtain ⟨z,c⟩ := v.refine_spec h d tc e₀ r (search_roots h tc j _ good A r)
    refine ⟨z,?_⟩
    simp only [search,searchCost,Nat.succ_mul n] at m ⊢
    omega

end Forest

end Orienteering.Binary
