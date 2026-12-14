import Orienteering.BandAxisGuessShape

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}


variable {Q' J' T' G G' : Nat}

theorem cost_mono (a : Q ≤ Q') (b : J ≤ J') (c : T ≤ T') (N m x y : Nat) :
    combinedBound N Q J T m x y ≤ combinedBound N Q' J' T' m x y := by
  have u := Nat.mul_le_mul_right N a
  have v := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 u)
    (Nat.mul_le_mul_left 2 a)) b
  have k : Series.count N Q J T m ≤ Series.count N Q' J' T' m :=
    Nat.add_le_add (Nat.mul_le_mul_right _ v) (table_mono (Nat.add_le_add u c) _ _)
  have w : changes N Q J x ≤ changes N Q' J' x :=
    Nat.add_le_add_right (Nat.add_le_add_left v _) _
  have z : switchCount N Q J T m x y ≤ switchCount N Q' J' T' m x y :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w))
      (table_mono (Nat.add_le_add_right (Nat.add_le_add u c) _) _ _)
  exact Nat.add_le_add (Nat.add_le_add_left k _) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)))

theorem walk_mono (a : Q ≤ Q') (b : T ≤ T') (c : G ≤ G') (N x y n : Nat) :
    maxWalk N Q T x y n G ≤ maxWalk N Q' T' x y n G' := by
  have u : pathCap N Q T ≤ pathCap N Q' T' :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left _ a)) b
  have q : outputCap N Q T x y ≤ outputCap N Q' T' x y :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _) _
  refine Nat.le_trans (Payload.mono_cap _ _ _ q) ?_
  unfold maxWalk Payload.capAt Payload.size
  omega

def tasks (c : Parameters) := c.M * (c.M * c.M)
def windowsAt (c : Parameters) := c.M * c.M
def leftRings (c : Parameters) := 4*budget c.M c.K c.C
def rightRings (c : Parameters) := 4*Carve.cash (budget c.M c.K c.C) c.K
def menuCap (c : Parameters) (N : Nat) :=
  combinedBound N (tasks c) (windowsAt c) (windowsAt c) (countAt c N) (leftRings c) (rightRings c)
def traceCap (c : Parameters) (N : Nat) :=
  maxWalk N (tasks c) (windowsAt c) (leftRings c) (rightRings c) N c.M

theorem menu_poly (c : Parameters) : Poly (menuCap c) :=
  combined_poly (constant _) (constant _) (constant _) (countAt_poly c) _ _

theorem trace_poly (c : Parameters) : Poly (traceCap c) :=
  walk_poly (constant _) (constant _) input (constant _) _ _

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
