import Orienteering.BinaryOuterLimits

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


variable {a y₀ : V} [DecidableEq V]

def tidy (k : Nat) (s t : V) : List V → Eval (List V)
  | [] => ⟨[],1⟩
  | x::xs =>
    let r := tidy k s t xs
    let u := occurs k x xs
    ⟨if x = s ∨ x = t ∨ u.out then r.out else x::r.out, r.work+u.work+6*(k+1)⟩

theorem tidy_eq (k : Nat) (a t : V) (vs : List V) :
    (tidy k a t vs).out = Orienteering.tidy a t vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp only [tidy,Orienteering.tidy,ih,occurs_iff]

def tidyRate (k n : Nat) := n*n*(2*(k+1))+1+6*(k+1)

theorem tidy_work (k : Nat) (a t : V) {vs : List V} (le : vs.length ≤ n*n) :
    (tidy k a t vs).work ≤ vs.length*tidyRate k n+1 := by
  induction vs with
  | nil => simp [tidy]
  | cons x xs ih =>
    have l : xs.length ≤ n*n := Nat.le_trans (Nat.le_succ _) le
    have v := ih l
    have p := Nat.le_trans (occurs_work k x xs)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
    simp only [tidy,List.length_cons,Nat.succ_mul xs.length]
    unfold tidyRate at *
    omega

def extract (k : Nat) (a t : V) : List (Row V) → Eval (List (List V))
  | [] => ⟨[],1⟩
  | x::xs =>
    let u := tidy k a t x.path
    let z := extract k a t xs
    ⟨u.out::z.out,u.work+z.work+4⟩

def extractRate (k n : Nat) := n*n*tidyRate k n+5

theorem extract_spec (k : Nat) (a t : V) (h : Paired (Matches k) rs ps)
    (le : ∀ p ∈ ps, p.path.length ≤ n*n) :
    (extract k a t rs).out = ps.map (fun p => Orienteering.tidy a t p.path) ∧
      (extract k a t rs).work ≤ ps.length*extractRate k n+1 := by
  induction h with
  | nil => simp [extract]
  | @cons x p xs ps c _ ih =>
    obtain ⟨u,d⟩ := List.forall_mem_cons.mp le
    obtain ⟨eq,work⟩ := ih d
    have b := Nat.le_trans (tidy_work k a t u)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ u) 1)
    simp only [extract,c.path,eq,tidy_eq,List.map_cons,List.length_cons,Nat.succ_mul ps.length]
    unfold extractRate at *
    exact ⟨trivial,by omega⟩

end Orienteering.Binary
