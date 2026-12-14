import Orienteering.LandmarkList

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


theorem cut_next (sub : (z::ys).Sublist xs) :
    ∃ as bs, xs = as ++ z::bs ∧ ys.Sublist bs := by
  induction xs with
  | nil => simp at sub
  | cons a xs ih =>
    rcases List.sublist_cons_iff.mp sub with h | ⟨bs,eq,m⟩
    · obtain ⟨l,r,e,k⟩ := ih h
      exact ⟨a::l,r,by rw [e]; rfl,k⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨[],xs,rfl,m⟩

theorem leg (left : ¬ r.zone.vet u) (right : ¬ r.zone.vet v)
    (size : xs.length + 1 ≤ r.count) (inside : ∀ w ∈ route u v xs, r.zone.allowed w) :
    Request r (u,v) (requests u v xs) :=
  ⟨⟨left,right⟩,req_trail ..,by rw [req_count]; exact size,row_legal (req_row inside)⟩

theorem req_split (u z v : V) (xs ys : List V) :
    requests u v (xs++z::ys) = requests u z xs ++ requests z v ys := by
  simp only [req_steps,steps_split]

theorem compare_segments (sub : ys.Sublist xs) (size : xs.length + 1 ≤ r.count)
    (inside : ∀ w ∈ route u v xs, r.zone.allowed w)
    (skip : ∀ w ∈ route u v ys, ¬ r.zone.vet w) :
    Compared r (requests u v ys) (steps u v xs) := by
  rw [← req_steps]
  induction ys generalizing u xs with
  | nil =>
    rw [requests,← List.append_nil (requests u v xs)]
    exact .add (leg (skip _ (.head _)) (skip _ (by simp [route])) size inside) .nil
  | cons z ys ih =>
    obtain ⟨as,bs,rfl,h⟩ := cut_next sub
    rw [req_split,requests]
    simp only [List.length_append,List.length_cons] at size
    apply Compared.add
    · apply leg (skip _ (.head _)) (skip _ (.tail _ (.head _))) (by omega)
      intro w m
      apply inside
      simp [route] at m ⊢
      grind
    apply ih h (by omega) _ (fun w m => skip w (.tail _ m))
    intro w m
    apply inside
    simp [route] at m ⊢
    grind

end Orienteering.Discount.Landmark
