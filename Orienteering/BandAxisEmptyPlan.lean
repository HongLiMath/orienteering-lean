import Orienteering.BandAxisFraction

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}

open RouteTable
variable {lo hi : Strip.State V} {o : List V}

variable {c : Parameters} {γ : Rat} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}

variable {area : Area I a R} {R' : Rat}

open Carve Carve.Band.Boundary
variable {ps : List (Part V)}


theorem no_window (min : 2 ≤ c.M) (ap : 0 ≤ (c.C:Rat)*g)
    (w : WithinStrip I a R x y o) (nets : Nets c I g β k k' (route x y o)) :
    Segment c I a g β R k k' x y (Prune.Path.steps x y o) [.gap (x,y)] [] 0 := by
  have p := trail_steps x y o
  have ne : Prune.Path.steps x y o ≠ [] := by cases o <;> simp [Prune.Path.steps]
  have seq : Sequence c I a g x y (Prune.Path.steps x y o) [.gap (x,y)] [] 0 := by
    simpa only [List.append_nil] using Sequence.gap p ne (Sequence.done y)
  have empty : markers x y [.gap (x,y)] = [] := by simp [markers,gaps,Search.ends]
  refine ⟨seq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [chain_steps]; exact w.once
  · rw [chain_steps]; exact w.limited
  · rw [chain_steps]; exact w.small
  · rw [chain_steps]; exact nets
  · simp [empty,Contacts]
  · simp [empty,InSequence]
  · simp only [List.length_cons,List.length_nil]; omega
  · simpa only [empty,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.mul_zero] using min
  · simp
  exact ap

theorem no_window_price (I : Instance V) (x y : V) (β α : Rat) (n : Nat) :
    guaranteed I x y β α [.gap (x,y)] n = -((n:Rat)*shareOf I.vertices.length α) := by
  simp only [guaranteed,reversals,Transport.span,total,windows,markers,gaps,List.flatMap_cons,
    List.flatMap_nil,Search.ends,if_true,List.append_nil,List.length_nil]
  grind

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
