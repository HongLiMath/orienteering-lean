import Orienteering.BinaryBlockPrices

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}

variable {X Y : Type} {xs : List X} {ys : List Y} {P : X → Y → Prop}
    {read : X → Eval Fraction} {value : Y → Rat}

def total (w : Nat) (f : X → Eval Fraction) : List X → Eval Fraction
  | [] => ⟨zero,1⟩
  | x::xs =>
    let a := f x
    let b := total w f xs
    let z := radd (w+1) a.out b.out
    ⟨z.out,a.work+b.work+z.work+6⟩

def sumCost (w m c : Nat) := m*(c+addCost (w+1)+6)+1

theorem sum_exact (d : Paired P xs ys)
    (h : ∀ x y, P x y → Holds b (read x).out (value y) ∧ (read x).work ≤ c)
    (a : (b+1)*ys.length ≤ w) :
    Holds ((b+1)*ys.length) (total w read xs).out (DP.total value ys) ∧
    (total w read xs).work ≤ sumCost w ys.length c := by
  induction d with
  | nil => exact ⟨Holds.zero _,by simp [total,sumCost]⟩
  | @cons x y xs ys v _ ih =>
    obtain ⟨z,e⟩ := h x y v
    rw [List.length_cons,Nat.mul_succ] at a
    obtain ⟨u,pay⟩ := ih (by omega)
    have r := radd_work (w+1) (read x).out (total w read xs).out
    simp only [total,DP.total,List.length_cons]
    constructor
    · exact (z.add u (by omega : b+(b+1)*ys.length+1 ≤ w)).mono (by rw [Nat.mul_succ]; omega)
    · simp only [sumCost,Nat.succ_mul ys.length] at pay ⊢
      omega

theorem sum_spec (d : Paired P xs ys)
    (h : ∀ x y, P x y → Holds b (read x).out (value y) ∧ (read x).work ≤ c) (l : ys.length ≤ m) :
    let w := (b+1)*m
    Holds w (total w read xs).out (DP.total value ys) ∧
    (total w read xs).work ≤ sumCost w m c := by
  have le := Nat.mul_le_mul_left (b+1) l
  obtain ⟨u,r⟩ := sum_exact d h le
  exact ⟨u.mono le,Nat.le_trans r (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)⟩

omit [DecidableEq V] in
theorem sum_weights (d : Paired (Matches k w) zs bs) (l : bs.length ≤ m) :
    let u := (w+1)*m
    let a := total u (fun z => ⟨z.weight,2⟩) zs
    Holds u a.out (DP.total Block.weight bs) ∧ a.work ≤ sumCost u m 2 :=
  sum_spec (read := fun z => ⟨z.weight,2⟩) (value := Block.weight)
    d (fun _ _ e => ⟨e.weight,Nat.le_refl 2⟩) l

end Flow

end Orienteering.Binary
