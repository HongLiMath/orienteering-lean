import Orienteering.BinaryAllBids

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def prior (w : Nat) (u : Bid V) : Option (Bid V) → Eval (Option (Bid V))
  | none => ⟨some u,4⟩
  | some v =>
    let test := atMost (w+1) u.1 v.1
    ⟨some (if test.out then u else v),test.work+6⟩

def fastest (w : Nat) : List (Bid V) → Eval (Option (Bid V))
  | [] => ⟨none,1⟩
  | u::vs =>
    let r := fastest w vs
    let t := prior w u r.out
    ⟨t.out,r.work+t.work+4⟩

omit [DecidableEq V] in
theorem fastest_spec (a : Paired (MatchesBid w) bs os) :
    Maybe (MatchesBid w) (fastest w bs).out (Growth.first os) := by
  induction a with
  | nil => exact .none
  | @cons u v bs os d _ ih =>
    simp only [fastest,Growth.first]
    generalize (fastest w bs).out = p at ih ⊢
    generalize Growth.first os = q at ih ⊢
    cases ih with
    | none => exact .some d
    | some h =>
      simp only [prior,d.amount.le h.amount]
      split
      · exact .some d
      · exact .some h

omit [DecidableEq V] in
theorem prior_work (w : Nat) (u : Bid V) (o : Option (Bid V)) :
    (prior w u o).work ≤ lessCost (w+1)+8 := by
  cases o <;> simp only [prior,atMost,less_work] <;> omega

def fastestCost (w n : Nat) := n*(lessCost (w+1)+12)+1

omit [DecidableEq V] in
theorem fastest_work (w : Nat) (l : bs.length ≤ n) :
    (fastest w bs).work ≤ fastestCost w n := by
  have r : (fastest w bs).work ≤ fastestCost w bs.length := by
    clear l
    induction bs with
    | nil => simp [fastest,fastestCost]
    | cons u vs ih =>
      have c := prior_work w u (fastest w vs).out
      simp only [fastest,fastestCost,List.length_cons,Nat.succ_mul vs.length]
      unfold fastestCost at ih
      omega
  exact Nat.le_trans r (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)

end Forest

end Orienteering.Binary
