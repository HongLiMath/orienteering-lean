import Orienteering.BinaryChoose

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


def gather (k : Nat) (rs : List (Row V)) : List DP.Key → Eval (List (Row V))
  | [] => ⟨[],1⟩
  | u::us =>
    let t := choose k u rs
    let z := gather k rs us
    ⟨match t.out with
     | none => z.out
     | some x => x::z.out, t.work+z.work+6⟩

theorem gather_correct (a : Paired (Matches k) rs ps) (us : List DP.Key) :
    Paired (Matches k) (gather k rs us).out (us.filterMap fun u => DP.choose u ps) := by
  induction us with
  | nil => exact .nil
  | cons u us ih =>
    have h := choose_correct a u
    simp only [gather,List.filterMap_cons]
    cases l : (choose k u rs).out <;> cases r : DP.choose u ps <;> rw [l,r] at h
    · exact ih
    · exact False.elim h
    · exact False.elim h
    · exact .cons h ih

def KeyRange (n : Nat) (us : List DP.Key) :=
  ∀ u ∈ us, u.1 ≤ n ∧ u.2 ≤ n

def gatherRate (k n m : Nat) := m*pickRate k n+7

theorem gather_work {us : List DP.Key} (k : Nat) (u : KeyRange n us) (l : rs.length ≤ m) :
    (gather k rs us).work ≤ us.length*gatherRate k n m+1 := by
  induction us with
  | nil => simp [gather]
  | cons v us ih =>
    obtain ⟨h,q⟩ := List.forall_mem_cons.mp u
    have f := ih q
    have p := Nat.le_trans (choose_work k v rs h.1 h.2)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
    simp only [gather,List.length_cons,Nat.succ_mul us.length]
    unfold gatherRate at *
    omega

def boardKeys (s c : Nat) :=
  (List.range (s+1)).flatMap fun i => (List.range (c+1)).map fun j => (i,j)

def finalKeys (s c : Nat) := (List.range (c+1)).map fun j => (s,j)

theorem key_range (a : i ≤ n) (b : j ≤ n) : KeyRange n (boardKeys i j) := by
  intro u m
  obtain ⟨p,h,q⟩ := List.mem_flatMap.mp m
  obtain ⟨t,h',rfl⟩ := List.mem_map.mp q
  exact ⟨Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp h)) a,
    Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp h')) b⟩

theorem final_range (a : i ≤ n) (b : j ≤ n) : KeyRange n (finalKeys i j) := by
  intro u m
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
  exact ⟨a,Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp h)) b⟩

end Orienteering.Binary
