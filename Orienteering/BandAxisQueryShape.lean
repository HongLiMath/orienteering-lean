import Orienteering.BandAxisMenuBounds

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


/-- Uniform dimensions, including every guess in a batch. -/
structure Shape (c : Parameters) (N : Nat) (u : Query V) : Prop where
  size : u.task.data.vertices.length = N
  gaps : u.plan.gaps.length ≤ c.M
  cuts : u.plan.n = N
  rows : u.n = N+1
  rounds : u.precision = Carve.Precision.rounds N (countAt c N)
  units : u.layout.units ≤ tasks c
  jobs : u.layout.groups.length ≤ windowsAt c
  links : u.layout.transitions.length ≤ windowsAt c
  small : u.scheme.small = leftRings c
  large : u.scheme.large = rightRings c

theorem item_shape (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (h : Bounded c.M c.U w) :
    Shape c I.vertices.length (item c I L i j a y g β nn w) := by
  let s := settings c I L i a y g β w
  let J := data c I L i j a y g β nn w
  have sz : J.vertices.length = I.vertices.length :=
    congrArg List.length (data_size ..)
  obtain ⟨_,_,le,short⟩ := h
  obtain ⟨jobs,units,links,gaps⟩ := dimensions (anchors := w.anchors) s J short
  refine ⟨sz,Nat.le_trans gaps le,sz,rfl,?_,Nat.le_trans units
    (Nat.mul_le_mul_right _ le),Nat.le_trans jobs (Nat.mul_le_mul_right _ le),
    Nat.le_trans links (Nat.mul_le_mul_right _ le),rfl,rfl⟩
  exact congrArg (fun t => Carve.Precision.rounds t s.m) sz

theorem shape (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β)
    (mem : u ∈ (build c I a b g β ρ nn).queries) : Shape c I.vertices.length u := by
  change u ∈ allQueries c I _ _ a g β nn at mem
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  exact item_shape _ _ _ _ _ _ _ _ _ ((guess_mem I).mp m)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
