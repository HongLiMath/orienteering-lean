import Orienteering.BandIntegerTotal

namespace Orienteering.Discount.Carve.Band.Returns
open DP
variable {V : Type} {I : Instance V} {x y z a u v w : V}
  {ls rs us ts vs xs ys : List V} {R c : Rat}

def last (x : V) : List V → V
  | [] => x
  | y::ys => last y ys

def distance (I : Instance V) (x : V) : List V → Rat
  | [] => 0
  | y::ys => I.d x y + distance I y ys

theorem join (I : Instance V) (x w : V) (xs ys : List V) :
    distance I x (xs ++ w::ys) = length I x w xs + distance I w ys ∧
    last x (xs ++ w::ys) = last w ys := by
  induction xs generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons v xs ih =>
    obtain ⟨le,endpt⟩ := ih v
    simp only [List.cons_append,distance,last,length,le,endpt,Rat.add_assoc,and_self]

/-- Keep a vertex witnessing the largest projection reached so far. -/
theorem peak (I : Instance V) (a z : V) (xs : List V) :
    ∃ p, (p = z ∨ p ∈ xs) ∧ I.d a z ≤ I.d a p ∧ ∀ u ∈ xs, I.d a u ≤ I.d a p := by
  induction xs with
  | nil => exact ⟨z,.inl rfl,Rat.le_refl,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,m,h,top⟩ := ih
    by_cases le : I.d a x ≤ I.d a p
    · exact ⟨p,m.imp_right (List.mem_cons_of_mem x),h,List.forall_mem_cons.mpr ⟨le,top⟩⟩
    have lt := Rat.le_of_lt (Rat.not_le.mp le)
    exact ⟨x,.inr (.head _),Rat.le_trans h lt,List.forall_mem_cons.mpr
      ⟨Rat.le_refl,fun u m => Rat.le_trans (top u m) lt⟩⟩

theorem via (I : Instance V) {p : V} (m : p ∈ xs ++ [w]) (a x : V) :
    2*I.d a p ≤ length I x w xs + I.d a x + I.d a w := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨ls,rs,rfl⟩ := List.append_of_mem m
    rw [join_length]
    have f := I.triangle a x p
    have h := I.triangle a w p
    rw [I.symm w p] at h
    have u := direct_le I x p ls
    have v := direct_le I p w rs
    grind
  rw [List.mem_singleton.mp m]
  have := direct_le I x w xs
  have := I.triangle a x w
  grind

end Orienteering.Discount.Carve.Band.Returns
