import Orienteering.BinaryFee

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}

variable {X : Type} {F : X → Eval Bool} {G : X → Bool} {us : List X}


def keepIf (f : X → Eval Bool) : List X → Eval (List X)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := f x
    let b := keepIf f xs
    ⟨if a.out then x::b.out else b.out,a.work+b.work+4⟩

def allTrue (f : X → Eval Bool) : List X → Eval Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let a := f x
    let b := allTrue f xs
    ⟨a.out && b.out,a.work+b.work+4⟩

theorem keep_eq (a : ∀ x, (F x).out = G x) (xs : List X) :
    (keepIf F xs).out = xs.filter G := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [keepIf,ih,a,List.filter_cons]

theorem all_eq (a : ∀ x, (F x).out = G x) (xs : List X) :
    (allTrue F xs).out = xs.all G := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [allTrue,ih,a,List.all_cons]

theorem test_work (a : ∀ x ∈ us, (F x).work ≤ m) (l : us.length ≤ n) :
    (keepIf F us).work ≤ visitCost n m ∧ (allTrue F us).work ≤ visitCost n m := by
  have h : (keepIf F us).work ≤ visitCost us.length m ∧
      (allTrue F us).work ≤ visitCost us.length m := by
    clear l
    induction us with
    | nil => simp [keepIf,allTrue,visitCost]
    | cons x xs ih =>
      obtain ⟨c,d⟩ := List.forall_mem_cons.mp a
      obtain ⟨u,v⟩ := ih d
      simp only [keepIf,allTrue,visitCost,List.length_cons,Nat.succ_mul xs.length]
      unfold visitCost at u v
      omega
  have z : visitCost us.length m ≤ visitCost n m :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1
  exact ⟨Nat.le_trans h.1 z,Nat.le_trans h.2 z⟩

def inList (k : Nat) (xs : List V) (v : V) := occurs k v xs

theorem inList_eq (k : Nat) (xs : List V) (v : V) :
    (inList k xs v).out = decide (v ∈ xs) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact occurs_iff ..

def findCost (k : Nat) := k*(2*(k+1))+1

theorem inList_work (v : V) (l : xs.length ≤ k) :
    (inList k xs v).work ≤ findCost k :=
  Nat.le_trans (occurs_work ..) (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

end Orienteering.Binary
