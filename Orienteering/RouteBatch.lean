import Orienteering.RouteLabels

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

/-- Each request retains its own endpoints in this step. Once all
paths are added, only the aggregate supply and demand will be used. -/
inductive Routes (n : Nat) : List (V × V) → List (V × V) → Prop where
  | nil : Routes n [] []
  | cons {x y es qs ps} : Trail x y es → es.length ≤ n →
      Routes n qs ps → Routes n ((x,y)::qs) (es ++ ps)

def routeAll (I : Instance V) (cost : V × V → Rat) (n : Nat) (qs : List (V × V)) :=
  qs.flatMap fun e => solveTo I cost e.2 n e.1

theorem route_spec (I : Instance V) (cost : V × V → Rat) (n : Nat) (qs : List (V × V)) :
    Routes (n+1) qs (routeAll I cost n qs) := by
  induction qs with
  | nil => exact .nil
  | cons e qs ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨p,h⟩ := solve_spec I cost y n x
    exact .cons p h ih

omit [DecidableEq V] in
theorem Routes.size (h : Routes n qs es) : es.length ≤ qs.length * n := by
  induction h with
  | nil => simp
  | cons path le _ ih =>
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem route_min (I : Instance V) (cost : V × V → Rat) (r : Routes n qs es) :
    total cost (routeAll I cost n qs) ≤ total cost es := by
  unfold routeAll
  induction r with
  | nil => exact Rat.le_refl
  | @cons x y es qs ps path le _ ih =>
    have eq := solve_min I cost path le
    unfold weighs at eq
    rw [List.flatMap_cons,total_append,total_append]
    dsimp only at *
    grind

def divergence (v : V) (e : V × V) : Rat :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

theorem Trail.net (h : Trail x y es) (v : V) :
    total (divergence v) es = divergence v (x,y) := by
  induction h with
  | nil => simp only [total,divergence]; grind
  | cons _ ih => rw [total,ih]; unfold divergence; dsimp only; grind

theorem Routes.net (h : Routes n qs es) (v : V) :
    total (divergence v) es = total (divergence v) qs := by
  induction h with
  | nil => rfl
  | cons p _ _ ih => rw [total_append,p.net,ih,total]

end Orienteering.Discount
