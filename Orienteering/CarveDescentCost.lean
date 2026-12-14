import Orienteering.CarveDescentRoute

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

open DP Poly Growth Prune.Path
variable {q d E : Nat} {n : Nat} {k : Nat → Nat} {rs : List (V × V)}

def outputCap (k : Nat → Nat) (n : Nat) :=
  let e := (2*n+1)*(n+1)
  let w := e+2
  let i := k n * (k n * (w*w))
  i + (i*e + 3*n*n*n)

theorem cap_poly (pk : Poly k) : Poly (outputCap k) := by
  have e := (((constant 2).times input).plus (constant 1)).times succ
  have w := e.plus (constant 2)
  have i := pk.times (pk.times (w.times w))
  exact i.plus ((i.times e).plus ((((constant 3).times input).times input).times input))

theorem cost_of_requests {qs : List (V × V)} (limit : qs.length ≤ 2*n+1) :
    iterations qs n (k n) + (iterations qs n (k n) * (qs.length*(n+1)) + 3*n*n*n)
      ≤ outputCap k n := by
  have e := Nat.mul_le_mul_right (n+1) limit
  have w := Nat.add_le_add_right e 2
  have i := Nat.mul_le_mul_left (k n) (Nat.mul_le_mul_left (k n) (Nat.mul_le_mul w w))
  exact Nat.add_le_add i (Nat.add_le_add (Nat.mul_le_mul i e) (Nat.le_refl _))

/-- Uniform over the input and the multiplier. This counts flow rounds
and returned arcs for the specified demands. -/
theorem uniform_routed (pk : Poly k) :
    ∃ C t : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V)
      (xs : List V) (q : Nat) (R : Rat), Routed I a b xs q R →
      let n := I.vertices.length
      ∃ rs, Pieces a b rs (steps a b xs) ∧
      ∀ (A : V → Bool) (lam U : Rat), A a = true → 0 ≤ lam →
        (∀ w, I.d a w ≤ U) → 0 < k n →
        let qs := requests a b rs
        let ts := paths I A lam qs n (k n)
        let bs := eligible (Growth.run I A lam).periods qs
        3*I.d a b + ((q:Rat)-3)*R < 3*total (metric I) (arcs ts) ∧
        total (metric I) (arcs ts) - rebate bs ts ≤
          objective (metric I) bs 1 (steps a b xs) + (n:Rat)*U/(k n:Rat) ∧
        iterations qs n (k n) + (arcs ts).length ≤ C*(n+1)^t := by
  obtain ⟨C,t,poly⟩ := cap_poly pk
  refine ⟨C,t,?_⟩
  intro V _ I a b xs q R h n
  obtain ⟨rs,p,many,f⟩ := h
  refine ⟨rs,p,?_⟩
  intro A lam U fixed pos diam acc qs ts bs
  obtain ⟨_,low,cost,count⟩ := f A lam U (k n) fixed pos diam acc
  exact ⟨low,cost,Nat.le_trans (Nat.add_le_add (Nat.le_refl _) count)
    (Nat.le_trans (cost_of_requests (k:=k) many) (poly n))⟩

end Orienteering.Discount.Carve.Scales
