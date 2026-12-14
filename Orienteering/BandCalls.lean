import Orienteering.BandCapInner

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Refine Poly
variable [DecidableEq V] {q E extra : Nat}
    (s : Scales (extra+3) (variationFactor q) E)

/-- For a single query count all trials, including the ones which
do not have the requested endpoints. The first term corresponds to the
direct library call. The second and third are the two parts of routes. -/
def libraries (I : Instance V) (a : V) (R : Rat) :=
  let k := extra/2+1
  let pairs := pairsOf I.vertices I.vertices
  localInspect s I a R +
    Param.visits (fun qs =>
      Param.visits (fun _ => localInspect s (masked I a R (8*R) k qs) a R) pairs) (choices I k) +
    Param.visits (fun _ => localInspect s I a R) pairs

def libraryBound (n : Nat) :=
  let k := extra/2+1
  let all := (n*n)*localBound s n
  localBound s n + Refine.listBound (n*n) k * all + all

theorem libraryBound_poly : Poly (libraryBound s) := by
  have both := input.times input
  have all := both.times (local_poly s)
  exact ((local_poly s).plus ((Refine.list_poly both (extra/2+1)).times all)).plus all

theorem libraries_le (I : Instance V) (a : V) (R : Rat) :
    libraries s I a R ≤ libraryBound s I.vertices.length := by
  let k := extra/2+1
  have ps := Nat.le_of_eq (pairs_size I.vertices I.vertices)
  have cs : (choices I k).length ≤ Refine.listBound (I.vertices.length*I.vertices.length) k := by
    rw [choices,← pairs_size]; exact words_size ..
  refine Nat.add_le_add (Nat.add_le_add (local_le s I a R) ?_) ?_
  · refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ cs)
    intro qs _
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ ps)
    exact fun _ _ => local_le s (masked I a R (8*R) k qs) a R
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ ps)
  exact fun _ _ => local_le s I a R

def perRadius (I : Instance V) (a : V) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun _ => libraries s J a R) I.vertices) (Strip.states I)) (Strip.states I)

def radiusBound (n : Nat) := Strip.space n * (Strip.space n * (n * libraryBound s n))

theorem radiusBound_poly : Poly (radiusBound s) := by
  have h : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  exact h.times (h.times (input.times (libraryBound_poly s)))

theorem perRadius_le (I : Instance V) (a : V) (R : Rat) :
    perRadius s I a R ≤ radiusBound s I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  exact fun _ _ => libraries_le s (Cuts.muted I (Scales.regionMask I a i j)) a R

end Orienteering.Discount.Carve.Band
