import Orienteering.BinaryJobs

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}
variable {J : InputJob} {P : Param.Job} {js : List InputJob} {ps : List Param.Job}

def top (k : Nat) (p : Fraction) : List InputJob → Eval Fraction
  | [] => ⟨zero,2⟩
  | z::zs =>
    let a := z.ceiling k p
    let t := top k p zs
    let u := atMost (2*k+1+1) a.out t.out
    ⟨if u.out then t.out else a.out,a.work+t.work+u.work+6⟩

def topCost (k n : Nat) := n*(upperCost k+lessCost (2*k+1+1)+8)+2

theorem HasJobs.top_spec (h : HasJobs k js ps) (d : Holds k p limit) (le : ps.length ≤ n) :
    Holds (2*k+1) (top k p js).out (Param.top limit ps) ∧
    (top k p js).work ≤ topCost k n := by
  induction h generalizing n with
  | nil => exact ⟨Holds.zero _,by simp [top,topCost]⟩
  | cons i _ ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      obtain ⟨a,c⟩ := i.upper d
      obtain ⟨b,v⟩ := ih (Nat.le_of_succ_le_succ le)
      simp only [top,Param.top,a.le b]
      constructor
      · split
        · exact b
        · exact a
      · simp only [atMost,less_work,topCost,Nat.succ_mul n] at v ⊢
        omega

def allPoints (k : Nat) (p q r : Fraction) (m : Nat) : List InputJob → Eval (List Fraction)
  | [] => ⟨[],1⟩
  | z::zs =>
    let u := z.points k p q r m
    let v := allPoints k p q r m zs
    ⟨u.out++v.out,u.work+v.work+4*(u.out.length+1)⟩

def allCost (k n : Nat) := manyCost n (localCost k) (Param.pointCount k)

theorem HasJobs.all_spec (h : HasJobs k js ps)
    (u : Holds (2*k+1) p hi) (a : 0 ≤ hi) (v : Holds k q limit)
    (s : Holds k r η) (l : m ≤ k) (e : ps.length ≤ n) :
    let z := allPoints k p q r m js
    let xs := ps.flatMap fun j => j.points hi limit η m
    Paired (Holds (gridWidth k)) z.out xs ∧
    z.work ≤ allCost k n ∧ xs.length ≤ n*Param.pointCount k := by
  induction h generalizing n with
  | nil => exact ⟨.nil,by simp [allPoints,allCost,manyCost],Nat.zero_le _⟩
  | cons i _ ih =>
    cases n with
    | zero => simp at e
    | succ n =>
      obtain ⟨d,c,len⟩ := i.local_spec u a v s l
      obtain ⟨b,f,sz⟩ := ih (Nat.le_of_succ_le_succ e)
      refine ⟨d.append b,?_,?_⟩
      · simp only [allPoints,allCost,manyCost,Nat.succ_mul n,d.length] at f ⊢
        omega
      · simp only [List.flatMap_cons,List.length_append,Nat.succ_mul n]
        omega

end Forest

end Orienteering.Binary
