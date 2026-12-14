import Orienteering.BandAxisFinishBoard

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

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}


omit [DecidableEq V] in
theorem adjusted_size {φ : V → Bool} {D : List V}
    (I : Instance V) (a x y : V) (β ρ : Rat) :
    (adjustedFront I a x y β ρ D φ).length ≤ I.vertices.length :=
  List.length_filter_le ..

omit [DecidableEq V] in
theorem all_count (b : Book V) (f : b.fixed.length ≤ k) (n : b.queries.length ≤ m)
    (size : ∀ u ∈ b.queries, (u.emit b.tasks b.limit b.mesh b.times).length ≤ h) :
    b.all.length ≤ k + m*h := by
  rw [Book.all,List.length_append]
  exact Nat.add_le_add f (Nat.le_trans
    (Loops.query_count (f := fun u : Query V => u.emit b.tasks b.limit b.mesh b.times) size)
    (Nat.mul_le_mul_right _ n))

theorem inner_card (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β) :
    let N := I.vertices.length
    Card I (build c I a b g β ρ nn) (stateBound c N) (arcCap c N) (traceCap c N) := by
  intro N
  let z := build c I a b g β ρ nn
  have gridLe := grid_count (batch_order c I a b g ρ nn) z.limit z.mesh
  obtain ⟨states,queries,fixed⟩ := book_size c I a b g ρ nn
  refine ⟨states,?_,?_,?_⟩
  · intro v mem
    change v ∈ borders I a b ++ extraPorts c I a g β ρ nn at mem
    rcases List.mem_append.mp mem with t|t
    · exact back_size I a b t
    obtain ⟨xy,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨D,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨φ,_,rfl⟩ := List.mem_map.mp t
    exact adjusted_size ..
  · refine all_count z fixed queries (h := gridCount (order c N)*menuCap c N) ?_
    intro u mem
    exact Nat.le_trans ((shape c I a b g ρ nn mem).emit z.tasks z.limit z.mesh)
      (Nat.mul_le_mul_right _ gridLe)
  intro p h
  rcases List.mem_append.mp h with u|u
  · exact Payload.fixed (ps := extraPorts c I a g β ρ nn) (I := I) (a := a) (t := b)
      (ex := []) (by simp) u
  obtain ⟨u,mem,yes⟩ := List.mem_flatMap.mp u
  exact (shape c I a b g ρ nn mem).payload (js := z.tasks) (limit := z.limit)
    (η := z.mesh) yes

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
