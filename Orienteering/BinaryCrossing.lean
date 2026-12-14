import Orienteering.BinarySpan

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

def crossWidth (l j : Nat) := (l+j+(l+j)+1)+(j+j+1)

def root (l j : Nat) (x y fx fy : Fraction) :=
  let a := rmul (l+j+1) y fx
  let d := rmul (l+j+1) x fy
  let c := rsub (l+j+(l+j)+1+1) a.out d.out
  let v := rsub (j+j+1+1) fx fy
  let r := rdiv (crossWidth l j+1) c.out v.out
  (⟨r.out,a.work+d.work+c.work+v.work+r.work+14⟩ : Eval _)

def rootCost (l j : Nat) :=
  mulCost (l+j+1)+mulCost (l+j+1)+(addCost (l+j+(l+j)+1+1)+2)+
    (addCost (j+j+1+1)+2)+cost (crossWidth l j+1)+14

theorem root_rep (a : Holds l p x) (d : Holds l q y)
    (u : Holds j p₁ x₁) (v : Holds j p₂ x₂) :
    Represents (root l j p q p₁ p₂).out (Param.root x y x₁ x₂) := by
  have c := (d.mul u (Nat.le_refl _)).sub (a.mul v (Nat.le_refl _)) (Nat.le_refl _)
  have e := u.sub v (Nat.le_refl _)
  simp only [root,Param.root,crossWidth]
  exact (c.div e (Nat.le_refl _)).rep

theorem root_work (l j : Nat) (p q a b : Fraction) :
    (root l j p q a b).work ≤ rootCost l j := by
  let x := rmul (l+j+1) q a
  let y := rmul (l+j+1) p b
  let c := rsub (l+j+(l+j)+1+1) x.out y.out
  let v := rsub (j+j+1+1) a b
  have g := Nat.add_le_add (rmul_work (l+j+1) q a) (rmul_work (l+j+1) p b)
  have e := Nat.add_le_add g (rsub_work (l+j+(l+j)+1+1) x.out y.out)
  have t := Nat.add_le_add e (rsub_work (j+j+1+1) a b)
  exact Nat.add_le_add_right
    (Nat.add_le_add t (Op.work .div (crossWidth l j+1) c.out v.out)) 14

end Forest

end Orienteering.Binary
