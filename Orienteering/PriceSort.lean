import Orienteering.PriceLocate

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

def place (x : Rat) : List Rat → Result (List Rat)
  | [] => ⟨[x],3⟩
  | y :: ys =>
    if x ≤ y then ⟨x :: y :: ys,5⟩ else
      let b := place x ys
      ⟨y :: b.out,b.work+5⟩

theorem place_perm (x : Rat) (xs : List Rat) : (place x xs).out.Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact .refl _
    exact (ih.cons y).trans (.swap x y ys)

theorem place_order (x : Rat) {xs : List Rat} (ok : xs.Pairwise (· ≤ ·)) :
    (place x xs).out.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    have p := List.pairwise_cons.mp ok
    rw [place]
    split
    next le =>
      refine List.pairwise_cons.mpr ⟨?_,ok⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact le
      exact Rat.le_trans le (p.1 _ h)
    next gt =>
      refine List.pairwise_cons.mpr ⟨?_,ih p.2⟩
      intro z mem
      rcases List.mem_cons.mp ((place_perm x ys).subset mem) with rfl|h
      · exact Rat.le_of_lt (Rat.not_le.mp gt)
      exact p.1 _ h

theorem place_work (x : Rat) (xs : List Rat) : (place x xs).work ≤ 5*xs.length+5 := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    simp only [place,List.length_cons]
    split <;> dsimp only <;> omega

def sort : List Rat → Result (List Rat)
  | [] => ⟨[],2⟩
  | x::xs =>
    let b := sort xs
    let d := place x b.out
    ⟨d.out,b.work+d.work+3⟩

theorem sort_perm (xs : List Rat) : (sort xs).out.Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (place_perm _ _).trans (ih.cons x)

theorem sort_order (xs : List Rat) : (sort xs).out.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact place_order x ih

theorem sort_work (xs : List Rat) : (sort xs).work ≤ xs.length*(5*xs.length+8)+2 := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih =>
    have p := place_work x (sort xs).out
    rw [(sort_perm xs).length_eq] at p
    simp only [sort,List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.mul_succ] at ih ⊢
    omega

end Orienteering.Growth.Param.PriceGrid
