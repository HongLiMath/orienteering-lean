import Orienteering.CarveBall

namespace Orienteering.Discount.Carve

variable {V : Type} {I : Instance V} {x : V} {D L j : Nat} {h : Rat} {xs : List V}

def shell (I : Instance V) (h : Rat) (x : V) (xs : List V) (j : Nat) :=
  outside I h x (ball I h x xs (j+1)) j

theorem shell_perm (I : Instance V) (nn : 0 ≤ h) (x : V) (xs : List V) (j : Nat) :
    (ball I h x xs j ++ shell I h x xs j).Perm (ball I h x xs (j+1)) := by
  have eq : ball I h x (ball I h x xs (j+1)) j = ball I h x xs j := by
    rw [ball,ball,ball,List.filter_filter]
    congr 1
    funext y
    simp only [inside]
    by_cases le : I.d x y ≤ (j:Rat)*h
    · have next : I.d x y ≤ ((j+1:Nat):Rat)*h := by
        rw [Rat.natCast_add,Rat.add_mul]; grind
      simp only [decide_eq_true next,decide_eq_true le,Bool.and_self]
    simp [le]
  have p : (ball I h x (ball I h x xs (j+1)) j ++ shell I h x xs j).Perm
      (ball I h x xs (j+1)) := List.filter_append_perm _ _
  rwa [eq] at p

theorem split (I : Instance V) (nn : 0 ≤ h) (x : V) (xs : List V) (j : Nat) :
    ((ball I h x xs j ++ shell I h x xs j) ++ outside I h x xs (j+1)).Perm xs :=
  ((shell_perm I nn x xs j).append_right _).trans (List.filter_append_perm _ _)

theorem thin (nn : 0 ≤ h)
    (low : D*(ball I h x xs (j+1)).length ≤ (D+1)*(ball I h x xs j).length) :
    D*(shell I h x xs j).length ≤ (ball I h x xs j).length := by
  rw [← (shell_perm I nn x xs j).length_eq,List.length_append,Nat.mul_add,Nat.add_mul,
    Nat.one_mul] at low
  omega

theorem smaller (I : Instance V) (nn : 0 ≤ h) (m : x ∈ xs) (j : Nat) :
    (outside I h x xs (j+1)).length < xs.length := by
  have p := (split I nn x xs j).length_eq
  have pos := List.length_pos_of_mem (center m nn I j)
  rw [List.length_append,List.length_append] at p
  omega

end Orienteering.Discount.Carve
