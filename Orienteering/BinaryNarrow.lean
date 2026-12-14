import Orienteering.BinaryIntercepts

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
variable {f : Fraction → Eval Bool} {g : Rat → Bool}

structure Answers (l m : Nat) (f : Fraction → Eval Bool) (g : Rat → Bool) : Prop where
  run : ∀ p x, Holds l p x → (f p).out = g x ∧ (f p).work ≤ m

def trim (l : Nat) (f : Fraction → Eval Bool) (a : Span) (p : Fraction) :=
  let u := less (l+1) a.low p
  let v := less (l+1) p a.high
  if u.out = true ∧ v.out = true then
    let b := f p
    let z : Span := if b.out then ⟨a.low,p⟩ else ⟨p,a.high⟩
    (⟨z,u.work+v.work+b.work+10⟩ : Eval _)
  else ⟨a,u.work+v.work+6⟩

def trimCost (l m : Nat) := lessCost (l+1)+lessCost (l+1)+m+10

theorem Bounds.trim_spec (a : Bounds l a₀ v₀) (d : Answers l m f g) (u : Holds l p x) :
    Bounds l (trim l f a₀ p).out (Param.trim g v₀ x) ∧
    (trim l f a₀ p).work ≤ trimCost l m := by
  obtain ⟨e,b⟩ := d.run p x u
  simp only [trim,Param.trim,Param.In,a.low.lt u,u.lt a.high,e,less_work]
  split
  · constructor
    · simp only
      split
      · exact ⟨a.low,u⟩
      · exact ⟨u,a.high⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_left b _) _
  · refine ⟨a,?_⟩
    simp only [trimCost]
    omega

def narrow (l : Nat) (f : Fraction → Eval Bool) (a : Span) : List Fraction → Eval Span
  | [] => ⟨a,2⟩
  | p::ps =>
    let z := trim l f a p
    let b := narrow l f z.out ps
    ⟨b.out,z.work+b.work+6⟩

def narrowCost (l m n : Nat) := n*(trimCost l m+6)+2

theorem Bounds.narrow_spec (a : Bounds l a₀ v₀) (d : Answers l m f g)
    (u : Paired (Holds l) rs xs) (e : xs.length ≤ n) :
    Bounds l (narrow l f a₀ rs).out (Param.narrow g v₀ xs) ∧
    (narrow l f a₀ rs).work ≤ narrowCost l m n := by
  induction u generalizing a₀ v₀ n with
  | nil => exact ⟨a,by simp [narrow,narrowCost]⟩
  | cons p _ ih =>
    obtain ⟨z,c⟩ := a.trim_spec d p
    simp only [List.length_cons] at e
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b,y⟩ := ih z (Nat.le_of_succ_le_succ e)
      refine ⟨b,?_⟩
      simp only [narrow,narrowCost,Nat.succ_mul n] at y ⊢
      omega

end Forest

end Orienteering.Binary
