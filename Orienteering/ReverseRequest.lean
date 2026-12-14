import Orienteering.PathRouting
import Orienteering.Reversal

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


variable {l r a : V} {zs : List (V × V)} {ts : List (Trip V)}

/-- As in Transport.Separated, the last deviation is stored first.
Use its two adjacent pieces with the middle segment reversed. -/
def requests (l r : V) : List (V × V) → List (V × V)
  | [] => [(l,r)]
  | (u,v) :: zs => (v,r) :: (v,u) :: requests l u zs

def asFlow (es : List (V × V)) :=
  es.map (fun e => Transport.Edge.mk e.1 e.2 1)

omit [DecidableEq V] in
theorem volume_eq (I : Instance V) (es : List (V × V)) :
    Transport.volume I (asFlow es) = total (metric I) es := by
  unfold Transport.volume asFlow metric
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons,total,total,ih]; simp [Rat.one_mul]

theorem as_net (es : List (V × V)) (x : V) :
    Transport.net (asFlow es) (Transport.dot x) = -total (divergence x) es := by
  unfold Transport.net asFlow
  induction es with
  | nil => simp only [List.map_nil,total]; grind
  | cons e es ih =>
    rw [List.map_cons,total,total,ih]
    unfold Transport.dot divergence; dsimp only; grind

theorem request_net (l r : V) (zs : List (V × V)) (x : V) :
    -total (divergence x) (requests l r zs) =
      Transport.demand l r zs (Transport.dot x) := by
  unfold Transport.demand Transport.dot
  induction zs generalizing r with
  | nil => simp only [requests,total,divergence]; grind
  | cons e zs ih =>
    obtain ⟨u,v⟩ := e
    specialize ih u
    simp only [requests,total,divergence] at ih ⊢; grind

theorem Paired.reversal (I : Instance V) (h : Paired (requests l r zs) ts)
    (a : V) (R : Rat) (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R)
    (sep : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    2 * (I.d a r - I.d a l) + Transport.span I zs ≤ 2 * total (metric I) (arcs ts) := by
  have bal : Transport.Balance l r zs (asFlow (arcs ts)) := by
    intro v
    rw [as_net,h.net,request_net]
  have pos : ∀ e ∈ asFlow (arcs ts), 0 ≤ e.amount := by
    intro e m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact show (0 : Rat) ≤ 1 by decide
  rw [← volume_eq]
  exact (Transport.reversal I a R sizes sep dev pos bal).2

end Orienteering.Discount
