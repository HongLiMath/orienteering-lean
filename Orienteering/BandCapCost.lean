import Orienteering.BandCapTrial

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks
open Scales Poly
namespace Band
variable {E q slots : Nat} (s : Scales slots (variationFactor q) E)

def comparisons (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions s.fineDepth))) :=
  let d := s.fineDepth
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  let f := e.region s c.metric c.a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N s.maximum (4*s.budget) E q
  let η := Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R)
  neighbors (grid [job f.J e.fixed] ((spanUnits q:Rat)*R) η m)

def pairBound (N : Nat) :=
  let v := nodes (subdivisions s.fineDepth) N
  Precision.limitCount v (Precision.ticks v s.maximum (4*s.budget) E q)

theorem pair_bound_poly : Poly (pairBound s) :=
  composed (f:=fun v => Precision.limitCount v (Precision.ticks v s.maximum (4*s.budget) E q))
    (g:=nodes (subdivisions s.fineDepth))
    (Precision.limit_poly (Precision.ticks_poly ..)) (node_poly _)

theorem comparisons_le (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions s.fineDepth))) :
    (comparisons s I a R e).length ≤ pairBound s I.vertices.length := by
  let d := s.fineDepth
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  let f := e.region s c.metric c.a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N s.maximum (4*s.budget) E q
  let η := Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R)
  have bound := Precision.limit_count f.J e.fixed ((spanUnits q:Rat)*R) η m
  have vertices : f.J.vertices.length = nodes n I.vertices.length := all_length I n
  refine Nat.le_trans (neighbor_length _) (Nat.le_trans bound ?_)
  unfold m N
  rw [vertices]
  exact Nat.le_refl _

def trialWork (I : Instance V) (a : V) (R : Rat) :=
  Param.visits (fun e => 1 +
    Param.visits (fun _ => 1+4*s.outputBound I.vertices.length) (comparisons s I a R e) +
    (earlyPaths s (s.outputBound I.vertices.length) I a s.fineDepth R e).length)
    (s.trials I s.fineDepth)

def trialCost (N : Nat) :=
  s.trialBound s.fineDepth N * (1+pairBound s N*(1+4*s.outputBound N)+s.outputBound N)

theorem trialCost_poly : Poly (trialCost s) :=
  (s.trial_poly s.fineDepth).times (((constant 1).plus
    ((pair_bound_poly s).times ((constant 1).plus ((constant 4).times s.output_poly)))).plus
    s.output_poly)

theorem trialWork_le (I : Instance V) (a : V) (R : Rat) :
    trialWork s I a R ≤ trialCost s I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (s.trial_count I _))
  intro e _
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ?_) ?_
  · refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (comparisons_le s I a R e))
    exact fun _ _ => Nat.le_refl _
  rw [earlyPaths_eq,List.length_take]
  exact Nat.min_le_left _ _

end Band

end Orienteering.Discount.Carve
