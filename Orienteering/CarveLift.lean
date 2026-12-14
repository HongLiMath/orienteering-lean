import Orienteering.CarveDirected
import Orienteering.LandmarkVariation

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Prune.Path Refine Growth.Cuts

def lifted (n : Nat) (qs : List (V × V)) : List (Node V n × Node V n) :=
  qs.map fun e => (.inl e.1,.inl e.2)

def subdivided (n : Nat) (es : List (V × V)) : List (Node V n × Node V n) :=
  es.flatMap fun e => steps (.inl e.1) (.inl e.2) (trail e.1 e.2 n n)

theorem trail_steps (x y : V) (xs : List V) : Trail x y (steps x y xs) := by
  induction xs generalizing x with
  | nil => exact .cons (.nil _)
  | cons u us ih => exact .cons (ih u)

theorem chain_steps (x y : V) (xs : List V) : chain x (steps x y xs) = route x y xs := by
  have aux : ∀ x : V, (steps x y xs).map Prod.snd = xs ++ [y] := by
    induction xs with
    | nil => intro; rfl
    | cons u us ih => intro x; rw [steps,List.map_cons,ih]; rfl
  rw [chain,aux]; rfl

theorem trail_lift (n : Nat) (p : Trail x y es) :
    Trail (.inl x) (.inl y) (subdivided n es) := by
  induction p with
  | nil => exact .nil _
  | cons _ ih => exact (trail_steps _ _ _).append ih

theorem pieces_lift (n : Nat) (p : Pieces x y qs es) :
    Pieces (.inl x) (.inl y) (lifted n qs) (subdivided n es) := by
  induction p with
  | base t => exact .base (trail_lift n t)
  | step _ m t ih =>
    simp only [subdivided,List.flatMap_append]
    exact .step ih (trail_lift n m) (trail_lift n t)

theorem sub_steps (n : Nat) (x y : V) (xs : List V) :
    subdivided n (steps x y xs) = steps (.inl x) (.inl y) (via n x y xs) := by
  induction xs generalizing x with
  | nil => simp [subdivided,steps,via]
  | cons u us ih =>
    rw [steps,via,steps_split,← ih]
    rfl

theorem via_path (n : Nat) (p : Pieces x y qs (steps x y xs)) :
    Pieces (.inl x) (.inl y) (lifted n qs) (steps (.inl x) (.inl y) (via n x y xs)) := by
  rw [← sub_steps]
  exact pieces_lift n p

theorem fine_tiny (p : Fine I g x (xs++[y])) : Tiny I g (steps x y xs) := by
  induction xs generalizing x with
  | nil =>
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact p.1
  | cons u us ih =>
    intro e m
    rcases List.mem_cons.mp m with eq|mt
    · subst e; exact p.1
    exact ih p.2 e mt

end Orienteering.Discount.Carve
