import Orienteering.LandmarkClose

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)

open Prune.Path (steps steps_split)
variable {r : Settings V} {xs ys zs : List V}


def requests (u v : V) : List V → Pairs V
  | [] => [(u,v)]
  | x::xs => (u,x)::requests x v xs

theorem req_steps (u v : V) (xs : List V) : requests u v xs = steps u v xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => rw [requests,steps,ih]

theorem req_trail (u v : V) (xs : List V) : Trail u v (requests u v xs) := by
  induction xs generalizing u with
  | nil => exact .cons (.nil _)
  | cons x xs ih => exact .cons (ih x)

theorem req_count (u v : V) (xs : List V) : (requests u v xs).length = xs.length + 1 := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => rw [requests,List.length_cons,ih,List.length_cons]

theorem req_length (I : Instance V) (u v : V) (xs : List V) :
    total (metric I) (requests u v xs) = Strip.along I.d (route u v xs) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    change I.d u x + total (metric I) (requests x v xs) =
      I.d u x + Strip.along I.d (route x v xs)
    rw [ih]

theorem req_row (inside : ∀ w ∈ route u v xs, Z.allowed w) :
    Row Z (route u v xs) u v (requests u v xs) := by
  refine ⟨req_trail ..,.head _,inside _ (.head _),inside _ (by simp [route]),?_,?_⟩
  · intro e m
    suffices e.1 ∈ route u v xs from ⟨this,inside _ this⟩
    clear inside
    induction xs generalizing u with
    | nil =>
      obtain rfl := List.mem_singleton.mp m
      exact .head _
    | cons x xs ih =>
      rcases List.mem_cons.mp m with rfl | h
      · exact .head _
      exact .tail _ (ih h)
  · intro w m
    clear inside
    induction xs generalizing u with
    | nil =>
      simp only [route,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact .inr ⟨_,.head _⟩
      exact .inl rfl
    | cons x xs ih =>
      rcases List.mem_cons.mp m with rfl | h
      · exact .inr ⟨_,.head _⟩
      rcases ih h with eq | ⟨a,k⟩
      · exact .inl eq
      exact .inr ⟨a,.tail _ k⟩

end Orienteering.Discount.Landmark
