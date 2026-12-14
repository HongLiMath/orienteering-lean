import Orienteering.ReversePieces

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


variable {l r a : V} {zs : List (V × V)} {p : Nat} {D : Rat}

def windowPaths (I : Instance V) (A : V → Bool) (lam : Rat) (l r : V)
    (zs : List (V × V)) (n p : Nat) :=
  paths I A lam (requests l r zs) n p

/-- A simultaneous upper and lower bound for the paths produced by
the algorithm. The comparison walk is not supplied to windowPaths. -/
theorem window_routing (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p)
    (original : Pieces l r zs es) (len : es.length ≤ n)
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (sep : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    let N := I.vertices.length
    let qs := requests l r zs
    let bs := eligible (run I A lam).periods qs
    let ts := windowPaths I A lam l r zs n p
    let h := total (metric I) (arcs ts)
    Paired qs ts ∧
      h - rebate bs ts ≤ objective (metric I) bs 1 es + (N : Rat)*D/(p : Rat) ∧
      2*(I.d a r - I.d a l) + Transport.span I zs ≤ 2*h ∧
      (arcs ts).length ≤ iterations qs n p * (qs.length * (n+1)) + 3*N*N*N := by
  obtain ⟨ps,feas,eq⟩ := original.comparison I (eligible (run I A lam).periods (requests l r zs)) len
  obtain ⟨ok,le,count⟩ := paths_spec I fixed pos bound pp feas
  rw [eq] at le
  exact ⟨ok,le,ok.reversal I a R sizes sep dev,count⟩

theorem window_saving (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p)
    (original : Pieces l r zs es) (len : es.length ≤ n)
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (sep : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    let N := I.vertices.length
    let bs := eligible (run I A lam).periods (requests l r zs)
    let ts := windowPaths I A lam l r zs n p
    let h := total (metric I) (arcs ts)
    2*(I.d a r - I.d a l) + Transport.span I zs ≤
      2*(2*rebate bs ts - h) + 4*objective (metric I) bs 1 es + 4*((N : Rat)*D/(p : Rat)) := by
  obtain ⟨_,upper,lower,_⟩ := window_routing I fixed pos bound pp original len sizes sep dev
  grind

end Orienteering.Discount
