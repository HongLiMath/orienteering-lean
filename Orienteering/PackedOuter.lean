import Orienteering.PackedPolynomial

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

/-- Query both endpoint pairs at each pivot, in exactly the order used
in the reduction. Arc labels are read at the preprocessing stage. -/
def fromPivots (G : Family V) (s t : V) (n : Nat) : List V → Result (List (List V))
  | [] => ⟨[],1⟩
  | u::us =>
    let left := preprocessed s u (G s u)
    let right := preprocessed u t (G u t)
    let tail := fromPivots G s t n us
    let out := (left.out.map (fun p => p++[u]) ++ right.out.map (fun p => u::p)) ++ tail.out
    ⟨out,left.work+right.work+tail.work+(left.out.length+right.out.length)*(n+8)+10⟩

theorem pivot_out (G : Family V) (s t : V) (n : Nat) (us : List V) :
    (fromPivots G s t n us).out = us.flatMap (arms (walks G) s t) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [fromPivots,answers,ih,List.flatMap_cons]; rfl

def winner (I : Instance V) (s t : V) (B : Rat) : List (List V) → Result (List V)
  | [] => ⟨[],1⟩
  | p::ps =>
    let z := winner I s t B ps
    let take := if length I s t p ≤ B ∧ reward I s t z.out < reward I s t p then p else z.out
    ⟨take,scanCharge I.vertices.length (max p.length z.out.length)+z.work⟩

theorem winner_eq (I : Instance V) (s t : V) (B : Rat) (ps : List (List V)) :
    (winner I s t B ps).out = best I s t B ps ∧
    (winner I s t B ps).work = scanWork I s t B I.vertices.length ps + 1 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    simp only [winner,ih.1,ih.2,best,scanWork,Nat.add_assoc]
    exact ⟨trivial,trivial⟩

def evaluateFamily (I : Instance V) (G : Family V) (s t : V) (B : Rat) :=
  let ps := fromPivots G s t I.vertices.length (pivots I s t)
  let z := winner I s t B ps.out
  (⟨z.out,ps.work+z.work+5*I.vertices.length+4⟩ : Result (List V))

theorem evaluateFamily_eq (I : Instance V) (G : Family V) (s t : V) (B : Rat) :
    (evaluateFamily I G s t B).out = algorithm I G s t B := by
  simp only [evaluateFamily,pivot_out,(winner_eq ..).1]
  rfl

end Orienteering.DP.Packed
