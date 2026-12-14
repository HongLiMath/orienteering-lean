import Orienteering.PayloadMove

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

omit [DecidableEq V] in
theorem build_bound (H : Pairs V) (ts : List (Trip V)) :
    Bounded (Loops.build H ts) (H.length+(arcs ts).length) := by
  intro p m
  obtain ⟨us,h,t⟩ := List.mem_flatMap.mp m
  have eq := (arcs_perm (Loops.ordered h)).length_eq
  rcases List.mem_append.mp t with a|a
  · rw [← eq]
    exact put_bound H us p a
  obtain rfl := List.mem_singleton.mp a
  simp only [List.length_append,eq,Nat.le_refl,and_self]

omit [DecidableEq V] in
theorem handoff_bound (ts : List (Trip V)) (a : H.length ≤ n) (b : G.length ≤ n) :
    Bounded (handoff ts H G) (n+(arcs ts).length) := by
  intro p mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact ⟨Nat.le_trans a (Nat.le_add_right ..),Nat.le_trans b (Nat.le_add_right ..)⟩
  rcases List.mem_cons.mp m with rfl|t
  · simp only [List.length_append]
    exact ⟨Nat.add_le_add_right a _,Nat.add_le_add_right b _⟩
  exact mono (build_bound G ts) (Nat.add_le_add_right b _) p t

omit [DecidableEq V] in
theorem augmented (ts : List (Trip V)) (h : Bounded ms n) :
    Bounded (augment ts ms) (n+(arcs ts).length) := by
  intro p m
  obtain ⟨q,z,a⟩ := List.mem_flatMap.mp m
  exact handoff_bound ts (h q z).1 (h q z).2 p a

end Orienteering.Growth.Completion.Payload
