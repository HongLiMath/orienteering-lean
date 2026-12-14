import Orienteering.BinarySelectCost

namespace Orienteering.Binary

open Bits
variable {V U W : Type} {k n m i j : Nat}

/-- Keys and table indices use unary counters. A comparison need
only inspect the smaller argument and one more constructor. -/
def sameIndex : Nat → Nat → Eval Bool
  | 0,0 => ⟨true,1⟩
  | 0,_+1 => ⟨false,1⟩
  | _+1,0 => ⟨false,1⟩
  | x+1,y+1 =>
    let t := sameIndex x y
    ⟨t.out,t.work+2⟩

theorem same_spec (i j : Nat) :
    ((sameIndex i j).out = true ↔ i = j) ∧ (sameIndex i j).work ≤ 2*i+1 := by
  induction i generalizing j with
  | zero => cases j <;> simp [sameIndex]
  | succ i ih =>
    cases j with
    | zero => simp [sameIndex]
    | succ j =>
      obtain ⟨h,t⟩ := ih j
      simp only [sameIndex,h,Nat.succ.injEq]
      exact ⟨trivial,by omega⟩

inductive Paired (P : U → W → Prop) : List U → List W → Prop where
  | nil : Paired P [] []
  | cons {x y xs ys} : P x y → Paired P xs ys → Paired P (x::xs) (y::ys)

variable {P : U → W → Prop} {xs us : List U} {ys vs : List W}

theorem Paired.length (h : Paired P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem Paired.append (h : Paired P xs ys) (g : Paired P us vs) :
    Paired P (xs++us) (ys++vs) := by
  induction h with
  | nil => exact g
  | cons p _ ih => exact .cons p ih

structure Row (V : Type) where
  node : Nat
  units : Nat
  path : List V
  credit : Fraction

structure Arc (V : Type) where
  src : Nat
  dst : Nat
  units : Nat
  emit : List V
  credit : Fraction

structure Matches (k : Nat) (x : Row V) (p : DP.Entry V) : Prop where
  node : x.node = p.node
  units : x.units = p.units
  path : x.path = p.path
  credit : Represents x.credit p.credit
  fits : Size k p.credit

structure Edge (k : Nat) (x : Arc V) (e : DP.Arc V) : Prop where
  src : x.src = e.src
  dst : x.dst = e.dst
  units : x.units = e.units
  emit : x.emit = e.emit
  credit : Represents x.credit e.credit
  fits : Size k e.credit


theorem Paired.paths {xs : List (Row V)} {ys : List (DP.Entry V)}
    (h : Paired (Matches k) xs ys) : xs.map Row.path = ys.map DP.Entry.path := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [List.map_cons,p.path,ih]

end Orienteering.Binary
