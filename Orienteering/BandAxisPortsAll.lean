import Orienteering.BandAxisPartition

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

def extraPorts (c : Parameters) (I : Instance V) (a : V) (g β ρ : Rat) (nn : 0 ≤ β) :=
  let table := allScans c I a g β ρ nn
  (Strip.orderedPairs I).flatMap fun xy =>
    (words I.vertices (2*c.M)).flatMap fun D =>
      table.map fun φ =>
        Port.mk xy.2 (adjustedFront I a xy.1 xy.2 β ρ D φ)

def portBound (c : Parameters) (N : Nat) :=
  N*N * (listBound N (2*c.M) * scansBound c N)

theorem extra_size (c : Parameters) (I : Instance V) (a : V)
    (g ρ : Rat) (nn : 0 ≤ β) :
    (extraPorts c I a g β ρ nn).length ≤ portBound c I.vertices.length := by
  unfold extraPorts portBound
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Strip.pair_size I))
  intro xy _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (words_size ..))
  intro D _
  rw [List.length_map]
  exact scans_count ..

theorem port_poly (c : Parameters) : Poly (portBound c) :=
  (input.times input).times ((list_poly input (2*c.M)).times (scans_poly c))

def initial (c : Parameters) (I : Instance V) (a b : V) (g β ρ : Rat) (nn : 0 ≤ β) :=
  let N := I.vertices.length
  Loops.prepare I a b (extraPorts c I a g β ρ nn) [] []
    (ceiling c N g) (spacingAt c N g) (countAt c N)

def build (c : Parameters) (I : Instance V) (a b : V) (g β ρ : Rat) (nn : 0 ≤ β) :=
  includeAll c I a b (initial c I a b g β ρ nn) g β nn

theorem boundary_port {nn : 0 ≤ β} (b : V) (x y : V) (m : φ ∈ allScans c I a g β ρ nn)
    (size : D'.length ≤ 2*c.M) :
    let book := build c I a b g β ρ nn
    ∃ k ≤ book.ports.length+1, (book.states I a b).vertex k = y ∧
      (book.states I a b).past k = adjustedFront I a x y β ρ D' φ := by
  intro book
  let port := Port.mk y (adjustedFront I a x y β ρ D' φ)
  have mem : port ∈ book.ports :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,Strip.pair_mem I x y,
      List.mem_flatMap.mpr ⟨_,word_mem _ _ _ I.complete size,List.mem_map.mpr ⟨_,m,rfl⟩⟩⟩))
  obtain ⟨k,lt,eq⟩ := List.getElem_of_mem mem
  have atK : atPort I a b book.ports (k+1) = port := by
    simp [atPort,show k ≠ book.ports.length by omega,List.getElem?_eq_getElem lt,eq]
  exact ⟨k+1,by omega,congrArg Port.vertex atK,congrArg Port.past atK⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
