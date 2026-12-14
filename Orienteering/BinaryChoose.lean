import Orienteering.BinaryRows

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


def Agree (k : Nat) : Option (Row V) → Option (DP.Entry V) → Prop
  | none,none => True
  | some x,some p => Matches k x p
  | _,_ => False

def hits (u : DP.Key) (x : Row V) : Eval Bool :=
  let a := sameIndex u.1 x.node
  let b := sameIndex u.2 x.units
  ⟨a.out && b.out,a.work+b.work+3⟩

theorem hits_iff (u : DP.Key) (h : Matches k x p) :
    (hits u x).out = true ↔ DP.key p = u := by
  simp only [hits,Bool.and_eq_true,(same_spec ..).1,h.node,h.units,DP.key]
  cases u
  simp [eq_comm]

def keep (k : Nat) (x : Row V) : Option (Row V) → Eval (Option (Row V))
  | none => ⟨some x,1⟩
  | some y =>
    let ok := atMost (k+1) y.credit x.credit
    ⟨if ok.out then some x else some y,ok.work+3⟩

def choose (k : Nat) (u : DP.Key) : List (Row V) → Eval (Option (Row V))
  | [] => ⟨none,1⟩
  | x::xs =>
    let t := choose k u xs
    let f := hits u x
    let h := if f.out then keep k x t.out else ⟨t.out,1⟩
    ⟨h.out,t.work+f.work+h.work+4⟩

theorem keep_correct {a : Option (Row V)} {b : Option (DP.Entry V)}
    (h : Matches k x p) (f : Agree k a b) :
    Agree k (keep k x a).out
      (match (generalizing := false) b with
       | none => some p
       | some q => if q.credit ≤ p.credit then some p else some q) := by
  cases a <;> cases b
  · exact h
  · exact False.elim f
  · exact False.elim f
  next y q =>
    have d : Matches k y q := f
    have t := atMost_iff (d.credit.fits d.fits) (h.credit.fits h.fits) d.credit h.credit
    simp only [keep,t]
    split
    · exact h
    · exact d

theorem choose_correct (h : Paired (Matches k) rs ps) (u : DP.Key) :
    Agree k (choose k u rs).out (DP.choose u ps) := by
  induction h with
  | nil => exact trivial
  | cons p _ ih =>
    simp only [choose,DP.choose,hits_iff u p]
    split
    · exact keep_correct p ih
    · exact ih

def pickRate (k n : Nat) := 4*n+lessCost (k+1)+16

theorem keep_work (k : Nat) (x : Row V) (w : Option (Row V)) :
    (keep k x w).work ≤ lessCost (k+1)+5 := by
  cases w <;> simp only [keep,atMost,less_work] <;> omega

theorem choose_work (k : Nat) (u : DP.Key) (rs : List (Row V))
    (a : u.1 ≤ n) (b : u.2 ≤ n) :
    (choose k u rs).work ≤ rs.length*pickRate k n+1 := by
  induction rs with
  | nil => simp [choose]
  | cons x xs ih =>
    have l := (same_spec u.1 x.node).2
    have r := (same_spec u.2 x.units).2
    have f := keep_work k x (choose k u xs).out
    simp only [choose,hits,List.length_cons,Nat.succ_mul xs.length]
    unfold pickRate at *
    split
    · omega
    · dsimp only; omega

end Orienteering.Binary
