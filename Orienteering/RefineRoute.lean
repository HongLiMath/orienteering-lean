import Orienteering.RefineTrail

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

open Growth.Completion.Restricted.Series.Loops


def expand (n : Nat) (x : V) : List V → List (Node V n)
  | [] => []
  | y::ys => trail x y n n ++ .inl y :: expand n y ys

def via (n : Nat) (x y : V) : List V → List (Node V n)
  | [] => trail x y n n
  | u::us => trail x u n n ++ .inl u :: via n u y us

theorem expand_via (n : Nat) (x y : V) (xs : List V) :
    expand n x (xs++[y]) = via n x y xs ++ [.inl y] := by
  induction xs generalizing x with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,expand,via,ih u,List.append_assoc,List.cons_append]

theorem expand_length (I : Instance V) (x : V) (xs : List V) (n : Nat) :
    Strip.along (subdivide I n).d (.inl x :: expand n x xs) = Strip.along I.d (x::xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [expand,← List.cons_append,along_cons,List.cons_append,whole_edge,ih v,Strip.along]

theorem expand_member (x y : V) (xs : List V) (n : Nat) :
    Sum.inl y ∈ expand n x xs ↔ y ∈ xs := by
  induction xs generalizing x with
  | nil => simp [expand]
  | cons v vs ih =>
    simp only [expand,List.mem_append,trail_aux,false_or,List.mem_cons,Sum.inl.injEq,ih]

theorem via_length (I : Instance V) (x y : V) (xs : List V) (n : Nat) :
    length (subdivide I n) (.inl x) (.inl y) (via n x y xs) = length I x y xs := by
  rw [← Strip.route_length,← Strip.route_length,route,← expand_via,expand_length]
  rfl

theorem via_mem (x y z : V) (xs : List V) (n : Nat) :
    Sum.inl z ∈ route (.inl x) (.inl y) (via n x y xs) ↔ z ∈ route x y xs := by
  rw [route,route,← expand_via,List.mem_cons,List.mem_cons,expand_member,Sum.inl.injEq]

theorem more_fine (small : Fine I t x (xs++[y])) (tail : Fine I t y ys) :
    Fine I t x (xs++y::ys) := by
  induction xs generalizing x with
  | nil => exact ⟨small.1,tail⟩
  | cons v vs ih => exact ⟨small.1,ih small.2⟩

theorem expand_fine (h : Fine I (((n+1:Nat):Rat)*t) x xs) :
    Fine (subdivide I n) t (.inl x) (expand n x xs) := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have a := trail_fine (I := I) (x := x) (y := y) (Nat.le_refl (n+1)) h.1
    rw [trail_next,site_end] at a
    rw [expand]
    exact more_fine a (ih h.2)

end Orienteering.Refine
