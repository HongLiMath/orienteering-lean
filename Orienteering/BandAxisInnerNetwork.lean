import Orienteering.BandAxisEmission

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


structure FitsSize (N : Program.Network V) (k : Nat) : Prop where
  sink : N.sink ≤ k
  arcs : N.arcs.length ≤ k
  paths : ∀ e ∈ N.arcs, e.emit.length ≤ k

def fixedCap (c : Parameters) (N : Nat) := N*N + stateBound c N * stateBound c N
def arcCap (c : Parameters) (N : Nat) := fixedCap c N +
  bookBound c N * (gridCount (order c N) * menuCap c N)
def innerCap (c : Parameters) (N : Nat) :=
  stateBound c N + arcCap c N + (traceCap c N + 2)

theorem fixed_poly (c : Parameters) : Poly (fixedCap c) :=
  (input.times input).plus ((stateBound_poly c).times (stateBound_poly c))

theorem arcs_poly (c : Parameters) : Poly (arcCap c) :=
  (fixed_poly c).plus ((bookBound_poly c).times
    ((composed grid_poly (order_poly c)).times (menu_poly c)))

theorem inner_poly (c : Parameters) : Poly (innerCap c) :=
  ((stateBound_poly c).plus (arcs_poly c)).plus ((trace_poly c).plus (constant 2))

theorem inner_size (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β) :
    FitsSize ((build c I a b g β ρ nn).network I a b) (innerCap c I.vertices.length) := by
  let z := build c I a b g β ρ nn
  let N := I.vertices.length
  have gridLe := grid_count (batch_order c I a b g ρ nn) z.limit z.mesh
  obtain ⟨states,queries,fixed⟩ := book_size c I a b g ρ nn
  have ct : (z.network I a b).arcs.length ≤ arcCap c N := by
    refine Nat.le_trans (builder_count I z a b _ ?_) (Nat.add_le_add fixed
      (Nat.mul_le_mul_right _ queries))
    intro u mem
    exact Nat.le_trans ((shape c I a b g ρ nn mem).emit z.tasks z.limit z.mesh)
      (Nat.mul_le_mul_right _ gridLe)
  refine ⟨?_,Nat.le_trans ct (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)),?_⟩
  · change z.ports.length+1 ≤ _
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) states)
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  intro e m
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
  refine Nat.le_trans (Payload.volume_le ..) (Nat.le_trans (Nat.add_le_add_right ?_ 2)
    (Nat.le_add_left ..))
  have has : p ∈ z.all := (List.mem_filter.mp h).1
  rcases List.mem_append.mp has with u|u
  · exact Payload.fixed (ps := extraPorts c I a g β ρ nn) (I := I) (a := a) (t := b)
      (ex := []) (by simp) u
  obtain ⟨u,mem,yes⟩ := List.mem_flatMap.mp u
  exact (shape c I a b g ρ nn mem).payload (js := z.tasks) (limit := z.limit)
    (η := z.mesh) yes

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
