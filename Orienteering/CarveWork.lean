import Orienteering.CarveProbe

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Param Refine Poly Loops

def prepare (I : Instance V) (g : Rat) (D L : Nat) (Z : List V) (w : Plan V) :=
  let v := run I (10*g) D L w.starts.length w.starts
  (jobs I g Z w.keep v.1,v.2)

theorem prepare_eq {M : Nat} {w : Plan V} (m : w ∈ proposals I M)
    (g : Rat) (D L : Nat) (Z : List V) :
    (prepare I g D L Z w).1 = w.groups I g D L Z ∧
    (prepare I g D L Z w).2 ≤ probes D L M := by
  have len := (proposal_size m).1
  have r := run_spec I (10*g) D L len w.starts.length
  exact ⟨congrArg (jobs I g Z w.keep) r.1,Nat.le_trans r.2 (Nat.mul_le_mul_right _ len)⟩

def probeCount (I : Instance V) (g : Rat) (D L M : Nat) :=
  Param.visits (fun w : Plan V => 1 + (run I (10*g) D L w.starts.length w.starts).2) (proposals I M)

omit [DecidableEq V] in
theorem probeCount_le (I : Instance V) (g : Rat) (D L M : Nat) :
    probeCount I g D L M ≤ countBound M I.vertices.length * (1 + probes D L M) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (proposal_count I M))
  apply visits_bound
  intro w m
  have len := (proposal_size m).1
  exact Nat.add_le_add_left (Nat.le_trans (run_spec I (10*g) D L len w.starts.length).2
    (Nat.mul_le_mul_right _ len)) 1

omit [DecidableEq V] in
/-- Includes each proposal and the distance tests in its partition.
The choice of input metric, anchors and accuracy radius is uniform. -/
theorem uniform_probes (D L M n : Nat) :
    ∃ C k : Nat, ∀ (V : Type) (I : Instance V) (g : Rat),
      probeCount (subdivide I n) g D L M ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := (composed (count_poly M) (node_poly n)).times (constant (1+probes D L M))
  refine ⟨C,k,?_⟩
  intro V I g
  have le := probeCount_le (subdivide I n) g D L M
  have eq : (subdivide I n).vertices.length = nodes n I.vertices.length := all_length I n
  rw [eq] at le
  exact Nat.le_trans le (h _)

end Orienteering.Discount.Carve
