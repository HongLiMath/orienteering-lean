import Orienteering.BandAxisScan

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

def scanSize (c : Parameters) (N : Nat) := 2 + N + countAt c N

def scanBound (c : Parameters) (N : Nat) :=
  2 * gridCount (scanSize c N) * ((countAt c N+1)*N)

theorem countAt_poly (c : Parameters) : Poly (countAt c) :=
  ticks_poly c.M c.K c.C (factor c.M c.F)

theorem scanSize_poly (c : Parameters) : Poly (scanSize c) :=
  ((constant 2).plus input).plus (countAt_poly c)

theorem scanBound_poly (c : Parameters) : Poly (scanBound c) :=
  ((constant 2).times (composed grid_poly (scanSize_poly c))).times
    (((countAt_poly c).plus (constant 1)).times input)

theorem core_size (c : Parameters) (w : Guess V) (eq : J.vertices = I.vertices) :
    Param.Size (coreJobs I J w) (countAt c I.vertices.length) (scanSize c I.vertices.length) := by
  refine ⟨?_,?_,?_⟩
  · change 2 ≤ 2 + I.vertices.length + countAt c I.vertices.length
    omega
  · unfold scanSize
    omega
  intro k m
  simp only [coreJobs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> simp only [job,scanSize] <;> try rw [eq]
  all_goals omega

variable (c : Parameters) (I : Instance V) (a x y : V) (g ρ : Rat) (nn : 0 ≤ β)
    (w : Guess V) (P : V → Bool)

theorem space_size :
    (space c I a x y g β nn w).vertices = I.vertices :=
  let f := trim c I x g β w
  (common_profiles (focused I x f) (axis I a x f) x nn (posts x y w)).1

theorem scan_count :
    (scanInterior c I a x y g β ρ nn w P).length ≤ scanBound c I.vertices.length := by
  let K := interior (space c I a x y g β nn w) x y ρ P
  have eq : K.vertices = I.vertices := space_size c I a x y g nn w
  have h := core_size c w eq
  apply Nat.le_trans (Cuts.catalog_size K w.fixed (coreJobs I K w)
    (ceiling c I.vertices.length g) (spacingAt c I.vertices.length g) (countAt c I.vertices.length))
  rw [eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (grid_count h _ _))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
