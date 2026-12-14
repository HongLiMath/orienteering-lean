import Orienteering.BinarySortPrices

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def keep (k : Nat) (p : Fraction) : List Fraction → Eval (List Fraction)
  | [] => ⟨[],1⟩
  | q::qs =>
    let a := atMost (k+1) zero q
    let b := atMost (k+1) q p
    let z := keep k p qs
    let ys := if a.out = true ∧ b.out = true then q::z.out else z.out
    ⟨ys,z.work+a.work+b.work+8⟩

def keepCost (k n : Nat) := n*(lessCost (k+1)+lessCost (k+1)+12)+1

theorem keep_spec (a : Holds k p hi) (u : Paired (Holds k) rs xs) (l : xs.length ≤ n) :
    Paired (Holds k) (keep k p rs).out (xs.filter fun x => decide (0 ≤ x ∧ x ≤ hi)) ∧
    (keep k p rs).work ≤ keepCost k n := by
  induction u generalizing n with
  | nil => exact ⟨.nil,by simp [keep,keepCost]⟩
  | @cons q y qs ys d _ ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨r,c⟩ := ih (Nat.le_of_succ_le_succ l)
      simp only [keep,List.filter_cons,decide_eq_true_eq,(Holds.zero k).le d,d.le a]
      constructor
      · split
        · exact .cons d r
        · exact r
      · simp only [atMost,less_work,keepCost,Nat.succ_mul n] at c ⊢
        omega

def ordered (k : Nat) (p : Fraction) (xs : List Fraction) :=
  let u := keep k p xs
  let z := sort k u.out
  (⟨zero :: (z.out ++ [p]),u.work+z.work+6*(xs.length+1)⟩ : Eval _)

def orderCost (k n : Nat) := keepCost k n+sortCost k n+6*(n+1)

theorem ordered_spec (a : Holds k p hi) (u : Paired (Holds k) rs xs) (l : xs.length ≤ n) :
    Paired (Holds k) (ordered k p rs).out (Param.ordered hi xs) ∧
    (ordered k p rs).work ≤ orderCost k n := by
  obtain ⟨r,c⟩ := keep_spec a u l
  obtain ⟨v,d⟩ := sort_spec r (Nat.le_trans (List.length_filter_le ..) l)
  have sz := Nat.le_trans (Nat.le_of_eq u.length) l
  exact ⟨.cons (Holds.zero _) (v.append (.cons a .nil)),Nat.add_le_add
    (Nat.add_le_add c d) (Nat.mul_le_mul_left _ (Nat.succ_le_succ sz))⟩

end Forest

end Orienteering.Binary
