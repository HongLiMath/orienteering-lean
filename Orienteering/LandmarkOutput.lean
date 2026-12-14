import Orienteering.LandmarkUniform

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)

open Loops.Accuracy (extent)
variable {a : V} {R : Rat} {o : List V} {J : Instance V}


def units (y : Proposal V) := 1 + y.trips.length + (arcs y.trips).length

def extras (N n : Nat) :=
  (Reserve.choices N)^n * (1+n+n*(2*N+4))

omit [DecidableEq V] in
theorem visits_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    Growth.Param.visits g (xs.map f) = Growth.Param.visits (fun t => g (f t)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,Param.visits,Param.visits,ih]

theorem extra_work (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) (pins : List V)
    (w : Rat) (u : V) (n : Nat) :
    Param.visits units ((Loops.catalogAt I A lam (100*w) (ball I u w) n).map
      (Proposal.mk pins)) ≤ extras I.vertices.length n := by
  rw [visits_map]
  refine Nat.le_trans (visits_bound ?_)
    (Nat.mul_le_mul_right _ (Loops.catalog_size I A pos _ _ n))
  intro ts m
  have h := Loops.catalog_length m
  unfold units
  dsimp only
  rw [h.1]
  exact Nat.add_le_add_left h.2 _

theorem out_work (I : Instance V) (r : Settings V) (pos : 0 ≤ r.price)
    (u : V) (w : Rat) (pins : List V) (out : Result V) (n : Nat) :
    Param.visits units (proposals I u w r pins out n) ≤
      (1 + sizeOfResult out) + extras I.vertices.length n := by
  rw [proposals,Param.visits]
  apply Nat.add_le_add _ (extra_work I r.fixed pos pins w u n)
  unfold better sizeOfResult
  split <;> dsimp only [units] <;> omega

def menuWork (I : Instance V) (r : Settings V) (u v : V) (w : Rat) (n k : Nat) :=
  Param.visits (fun row =>
    work r.count r.precision row + Param.visits (fun y => units y.2)
      (options I r u v w n row)) (solve I (localize I r u w) u v k)

def rangeBound (N cnt acc n k : Nat) :=
  Refine.listBound N (2*k+1) *
    (2*rowBound N cnt acc (2*k+2) + 1 + extras N n)

end Orienteering.Discount.Landmark
