import Orienteering.BandAxisPortsAll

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

def stateBound (c : Parameters) (N : Nat) := Strip.space N + portBound c N + 2

def bookBound (c : Parameters) (N : Nat) := queryBound c N (stateBound c N)

theorem stateBound_poly (c : Parameters) : Poly (stateBound c) :=
  (((constant 2).plus ((input.times input).times (constant 2))).plus
    (port_poly c)).plus (constant 2)

theorem bookBound_poly (c : Parameters) : Poly (bookBound c) :=
  query_poly c (stateBound_poly c)

theorem book_size (c : Parameters) (I : Instance V) (a b : V)
    (g ρ : Rat) (nn : 0 ≤ β) :
    let book := build c I a b g β ρ nn
    let N := I.vertices.length
    book.ports.length + 2 ≤ stateBound c N ∧
    book.queries.length ≤ bookBound c N ∧
    book.fixed.length ≤ N*N + stateBound c N * stateBound c N := by
  intro book N
  let ps := extraPorts c I a g β ρ nn
  let L := book.states I a b
  have size : book.ports.length + 2 ≤ stateBound c N := by
    change (borders I a b ++ ps).length + 2 ≤ _
    rw [List.length_append,borders,List.length_map]
    exact Nat.add_le_add_right (Nat.add_le_add (Strip.states_le I) (extra_size ..)) 2
  refine ⟨size,?_,?_⟩
  · apply Nat.le_trans (query_count c I L (book.ports.length+2) a g nn)
    exact Nat.mul_le_mul size (Nat.mul_le_mul_right _ size)
  change (passesFor I ps ++ singles I a b book.ports ++ []).length ≤ _
  rw [List.append_nil,List.length_append,passesFor,List.length_map]
  apply Nat.add_le_add (Strip.pair_size I)
  unfold singles
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _
    (show (List.range (book.ports.length+2)).length ≤ stateBound c N by simpa using size))
  intro i _
  rw [List.length_map,List.length_range]
  exact size

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
