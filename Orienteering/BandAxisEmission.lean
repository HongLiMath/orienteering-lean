import Orienteering.BandAxisQueryShape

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

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}


omit [DecidableEq V] in
theorem Shape.emit (h : Shape c N u) (js : List Job) (limit η : Rat) :
    (u.emit js limit η (countAt c N)).length ≤
      (grid js limit η (countAt c N)).length * menuCap c N := by
  unfold Query.emit
  rw [List.length_map]
  have z := @all_prices u.task.U u.task.eq u.task.data u.task.keep u.plan u.scheme
    η limit (countAt c N) u.n u.precision js u.layout
  rw [h.size,h.small,h.large] at z
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (cost_mono h.units h.jobs h.links _ _ _ _))

omit [DecidableEq V] in
theorem Shape.payload (h : Shape c N u)
    (mem : v₀ ∈ u.emit js limit η (countAt c N)) :
    Payload.volume v₀ ≤ traceCap c N := by
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
  change (e.emit.filterMap u.restore).tail.length ≤ _
  rw [List.length_tail]
  letI := u.task.eq
  have t := whole_walk m
  rw [h.size,h.small,h.large,h.cuts] at t
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (List.length_filterMap_le ..)
    (Nat.le_trans t (walk_mono h.units h.links h.gaps _ _ _ _)))

def order (c : Parameters) (N : Nat) := N+bookBound c N+countAt c N

theorem order_poly (c : Parameters) : Poly (order c) :=
  (input.plus (bookBound_poly c)).plus (countAt_poly c)

theorem batch_order (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat)
    (nn : 0 ≤ β) :
    Param.Size (build c I a b g β ρ nn).tasks (countAt c I.vertices.length)
      (order c I.vertices.length) := by
  have num := (book_size c I a b g ρ nn).2.1
  unfold order
  refine ⟨?_,by omega,?_⟩
  · rw [Book.tasks,List.length_map]; omega
  intro z m
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
  rw [(shape c I a b g ρ nn h).size]; omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
