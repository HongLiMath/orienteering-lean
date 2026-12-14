import Orienteering.FractionalRoutes

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


/-- For p > 0 use K = p w² and T = p K, where w bounds the
magnitude of every observed change. The error in the average cost
is then at most the sum of the block prices divided by p. -/
def ceilingRate (qs : List (V × V)) (n p : Nat) := p * (width qs n * width qs n)
def iterations (qs : List (V × V)) (n p : Nat) := p * ceilingRate qs n p

def fractional (I : Instance V) (d : V × V → Rat) (bs : List (Block V))
    (qs : List (V × V)) (n p : Nat) :=
  rounds I d qs n (ceilingRate qs n p) (initial bs) (iterations qs n p)

variable {p : Nat}

omit [DecidableEq V] in
theorem rate_pos (qs : List (V × V)) (n : Nat) (pos : 0 < p) : 0 < ceilingRate qs n p := by
  have w : 0 < width qs n := Nat.succ_pos _
  exact Nat.mul_pos pos (Nat.mul_pos w w)

omit [DecidableEq V] in
theorem iterations_pos (qs : List (V × V)) (n : Nat) (pos : 0 < p) : 0 < iterations qs n p :=
  Nat.mul_pos pos (rate_pos qs n pos)

theorem fractional_scaled (I : Instance V) (d : V × V → Rat) (bs : List (Block V))
    (pos : 0 < p) (r : Routes n qs ds) :
    let T := iterations qs n p
    let K := ceilingRate qs n p
    objective d bs T (fractional I d bs qs n p) ≤
      (T : Rat) * objective d bs 1 ds + (K : Rat) * total Block.weight bs := by
  let K : Rat := ceilingRate qs n p
  let w : Rat := width qs n
  let T := iterations qs n p
  have kp : 0 < K := Rat.natCast_pos.mpr (rate_pos qs n pos)
  have e : (T : Rat)*(w*w) = K*K := by
    dsimp only [T,iterations,K,w,ceilingRate]
    simp only [Rat.natCast_mul]
    grind
  have a := average_bound (qs := qs) I d bs T (show 0 ≤ K by grind) r
  dsimp only at a ⊢
  rw [e] at a
  apply Rat.not_lt.mp
  intro bad
  have diff := Rat.mul_pos kp (show 0 <
      objective d bs T (fractional I d bs qs n p) -
      ((T : Rat) * objective d bs 1 ds + K * total Block.weight bs) by grind)
  unfold fractional at diff
  grind

theorem fractional_cost (I : Instance V) (d : V × V → Rat) (bs : List (Block V))
    (pos : 0 < p) (r : Routes n qs ds) :
    let T := iterations qs n p
    objective d bs T (fractional I d bs qs n p) / (T : Rat) ≤
      objective d bs 1 ds + total Block.weight bs / (p : Rat) := by
  let T := iterations qs n p
  let f := objective d bs T (fractional I d bs qs n p)
  let w := total Block.weight bs
  have a := fractional_scaled I d bs pos r
  have tp : 0 < (T : Rat) := Rat.natCast_pos.mpr (iterations_pos qs n pos)
  have pp : 0 < (p : Rat) := Rat.natCast_pos.mpr pos
  have left : f / T * T = f := Rat.div_mul_cancel (Rat.ne_of_gt tp)
  have right : w / p * T = w * ceilingRate qs n p := by
    rw [show T = p * ceilingRate qs n p from rfl,Rat.natCast_mul,← Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt pp)]
  change f / T ≤ objective d bs 1 ds + w / p
  have ub : f ≤ (T : Rat)*objective d bs 1 ds + ceilingRate qs n p*w := a
  apply Rat.not_lt.mp
  intro bad
  have := Rat.mul_pos tp
    (show 0 < f / T - (objective d bs 1 ds + w / p) by grind)
  grind

end Orienteering.Discount
