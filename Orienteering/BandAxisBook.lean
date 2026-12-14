import Orienteering.BandAxisComponent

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

variable {base : Book V}

def allQueries (c : Parameters) (I : Instance V) (L : DP.Labels V) (N : Nat)
    (a : V) (g β : Rat) (nn : 0 ≤ β) :=
  (List.range N).flatMap fun i =>
    (List.range N).flatMap fun j =>
      I.vertices.flatMap fun y => batch c I L i j a y g β nn

def includeAll (c : Parameters) (I : Instance V) (a b : V) (base : Book V)
    (g β : Rat) (nn : 0 ≤ β) : Book V :=
  {base with queries := base.queries ++
     allQueries c I (base.states I a b) (base.ports.length+2) a g β nn}

theorem in_book (c : Parameters) (I : Instance V) (a b : V) (base : Book V)
    (g : Rat) (nn : 0 ≤ β) (start : i ≤ base.ports.length+1) (finish : j ≤ base.ports.length+1)
    (y : V) (bound : Bounded c.M c.U w) :
    let book := includeAll c I a b base g β nn
    item c I (book.states I a b) i j a y g β nn w ∈ book.queries :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨y,I.complete y,item_mem _ _ _ _ _ _ _ _ _ _ _ bound⟩⟩⟩))

def queryBound (c : Parameters) (N P : Nat) :=
  P * (P * (N * guessesBound c.M c.U N))

theorem query_count (c : Parameters) (I : Instance V) (L : DP.Labels V) (N : Nat)
    (a : V) (g : Rat) (nn : 0 ≤ β) :
    (allQueries c I L N a g β nn).length ≤ queryBound c I.vertices.length N := by
  unfold allQueries queryBound
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro i _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro j _
  exact flat_size fun _ _ => batch_count ..

theorem query_poly (c : Parameters) {P : Nat → Nat} (h : Poly P) :
    Poly (fun N => queryBound c N (P N)) :=
  h.times (h.times (Poly.input.times (guesses_poly c.M c.U)))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
