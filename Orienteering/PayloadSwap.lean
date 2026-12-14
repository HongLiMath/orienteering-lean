import Orienteering.PayloadNetwork

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

open Discount.Landmark Landmarks
variable {task : Landmarks.Task V} {d : Settings V} {u v a t : V} {D B R : Rat}
  {c : Config} {q : Guess V} {w₁ w₂ : Landmark.Proposal V}

theorem additional (I : Instance V) (fs : List (Frame V)) (xs ys : List V)
    (H : Pairs V) (ts : List (Trip V)) :
    Bounded (addTo I fs xs H ys ts) (H.length+(arcs ts).length) := by
  let zs := arrange I (unpaid fs xs H ys) [] ts
  have eq : (arcs zs).length = (arcs ts).length := (arcs_perm (arranged I _ _ _)).length_eq
  intro p m
  rcases List.mem_append.mp m with a|a
  · rw [← eq]
    exact put_bound H zs p a
  obtain rfl := List.mem_singleton.mp a
  change (H ++ arcs zs).length ≤ _ ∧ (H ++ arcs ts).length ≤ _
  simp only [List.length_append,eq,Nat.le_refl,and_self]

theorem swap_bound (I : Instance V) (fs : List (Frame V)) (xs ys : List V)
    (ts us : List (Trip V)) :
    Bounded (Landmark.swap I fs xs ts ys us) ((arcs ts).length+(arcs us).length) := by
  intro p m
  rcases List.mem_append.mp m with a|a
  · rcases List.mem_append.mp a with a|a
    · exact additional I fs xs ys (arcs ts) us p a
    obtain rfl := List.mem_singleton.mp a
    simp [Nat.add_comm]
  rw [Nat.add_comm]
  exact additional I fs ys xs (arcs us) ts p a

theorem transit_bound (I : Instance V) (d : Settings V) (r D B : Rat)
    (a : Landmark.units w₁ ≤ n) (b : Landmark.units w₂ ≤ n) :
    Bounded (transit I d r D B w₁ w₂) (7*n) := by
  have left := short_count I d B w₁
  have right := short_count I {d with price:=r} B w₂
  have bound := (pivot_count I d D B w₁).2
  have m : (arcs w₁.trips).length ≤ n := by unfold Landmark.units at a; omega
  apply append
  · exact mono (swap_bound _ _ _ _ _ _) (by omega)
  exact mono (swap_bound _ _ _ _ _ _) (by omega)

end Orienteering.Growth.Completion.Payload
