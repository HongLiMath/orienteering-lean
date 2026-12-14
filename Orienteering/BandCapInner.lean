import Orienteering.BandCapPools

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

def tries (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions s.fineDepth))) :=
  let d := s.fineDepth
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  let f := e.region s c.metric c.a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N s.maximum (4*s.budget) E q
  let η := Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R)
  combinations f.J e.fixed (s.cfg R f) [job f.J e.fixed] ((spanUnits q:Rat)*R) η m

def triesBound (N : Nat) :=
  pairBound s N * togetherBound (nodes (subdivisions s.fineDepth) N)
    (4*s.budget) (4*cash s.budget s.diameter)

theorem tries_bound_poly : Poly (triesBound s) := by
  have p := composed (f:=fun N => togetherBound N (4*s.budget) (4*cash s.budget s.diameter))
    (g:=nodes (subdivisions s.fineDepth)) (together_poly ..) (node_poly _)
  exact (pair_bound_poly s).times p

theorem tries_le (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions s.fineDepth))) :
    tries s I a R e ≤ triesBound s I.vertices.length := by
  let d := s.fineDepth
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  let f := e.region s c.metric c.a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N s.maximum (4*s.budget) E q
  let η := Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R)
  have vertices : f.J.vertices.length = nodes n I.vertices.length := all_length I n
  refine Nat.le_trans (combinations_le f.J e.fixed (s.cfg R f) ((spanUnits q:Rat)*R) η m) ?_
  unfold m N
  rw [vertices]
  exact Nat.le_refl _

def localInspect (I : Instance V) (a : V) (R : Rat) :=
  trialWork s I a R +
    Param.visits (tries s I a R) (s.trials I s.fineDepth)

def localBound (N : Nat) :=
  trialCost s N + s.trialBound s.fineDepth N * triesBound s N

theorem local_poly : Poly (localBound s) :=
  (trialCost_poly s).plus ((s.trial_poly s.fineDepth).times (tries_bound_poly s))

theorem local_le (I : Instance V) (a : V) (R : Rat) :
    localInspect s I a R ≤ localBound s I.vertices.length := by
  apply Nat.add_le_add (trialWork_le s I a R)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (s.trial_count I _))
  exact fun e _ => tries_le s I a R e

end Band

end Orienteering.Discount.Carve
