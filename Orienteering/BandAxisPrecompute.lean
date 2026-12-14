import Orienteering.BandAxisScanWork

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

def betweenStates (I : Instance V) (a : V) (lo hi : Strip.State V) (v : V) :=
  decide (v ∉ Strip.past I a lo ∧ v ∈ Strip.past I a hi)

/-- The first pass uses only midpoint states, including the two
outer states. There is no recursive enumeration of new cuts. -/
def allScans (c : Parameters) (I : Instance V) (a : V) (g β ρ : Rat) (nn : 0 ≤ β) :=
  (Strip.orderedPairs I).flatMap fun xy =>
    (Strip.states I).flatMap fun lo =>
      (Strip.states I).flatMap fun hi =>
        (guesses I c.M c.U).flatMap fun w =>
          scanInterior c I a xy.1 xy.2 g β ρ nn w (betweenStates I a lo hi)

theorem scanned (c : Parameters) (I : Instance V) (a x y : V)
    (g ρ : Rat) (nn : 0 ≤ β) (lo hi : Strip.State V)
    (h : w ∈ guesses I c.M c.U) :
    scanInterior c I a x y g β ρ nn w (betweenStates I a lo hi) ⊆ allScans c I a g β ρ nn :=
  fun _ m => List.mem_flatMap.mpr ⟨_,Strip.pair_mem I x y,
    List.mem_flatMap.mpr ⟨_,Strip.all_states I lo,
      List.mem_flatMap.mpr ⟨_,Strip.all_states I hi,List.mem_flatMap.mpr ⟨_,h,m⟩⟩⟩⟩

def scansBound (c : Parameters) (N : Nat) :=
  (N*N) * (Strip.space N * (Strip.space N * (guessesBound c.M c.U N * scanBound c N)))

theorem scans_count (c : Parameters) (I : Instance V) (a : V)
    (g ρ : Rat) (nn : 0 ≤ β) :
    (allScans c I a g β ρ nn).length ≤ scansBound c I.vertices.length := by
  unfold allScans scansBound
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Strip.pair_size I))
  intro xy _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro lo _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro hi _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (guesses_count ..))
  exact fun w _ => scan_count ..

theorem scans_poly (c : Parameters) : Poly (scansBound c) := by
  have states : Poly Strip.space := (constant 2).plus ((input.times input).times (constant 2))
  exact (input.times input).times (states.times (states.times
    ((guesses_poly c.M c.U).times (scanBound_poly c))))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
