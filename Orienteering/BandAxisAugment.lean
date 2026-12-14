import Orienteering.BandAxisNet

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

/-- An extra sample may be taken for another window. If it lies
within the covered portion, simply join it to this chain. -/
def augment (I : Instance V) (t : Rat) (S vs : List V) :=
  S ++ vs.filter (Carve.keep I S t)

omit [DecidableEq V] in
theorem extend_samples (tp : 0 ≤ t) (sub : S ⊆ vs) (chain : Cuts.Chains I t S) :
    augment I t S vs ⊆ vs ∧ Cuts.Chains I t (augment I t S vs) ∧
    ∀ v ∈ vs, Cuts.Nearby I t S v → v ∈ augment I t S vs := by
  refine ⟨?_,?_,?_⟩
  · intro v m
    exact (List.mem_append.mp m).elim (fun h => sub h) (fun h => (List.mem_filter.mp h).1)
  · intro A pins u mu v mv
    have near (z : V) (m : z ∈ augment I t S vs) : Cuts.Nearby I t S z := by
      rcases List.mem_append.mp m with m|m
      · exact ⟨_,m,by rw [I.diag]; exact tp⟩
      exact Carve.keep_iff.mp (List.mem_filter.mp m).2
    exact chain.near (fun v m => pins v (List.mem_append.mpr (.inl m))) (near _ mu) (near _ mv)
  exact fun _ m h => List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,Carve.keep_iff.mpr h⟩))

def coverRadius (c : Parameters) (g : Rat) :=
  4*g+(c.K:Rat)*g+buffer c g+sampleTime c.M c.K c.C g+(c.C:Rat)*g

theorem cover_le (tp : 0 ≤ sampleTime c.M c.K c.C g) :
    4*g+(c.K:Rat)*g+buffer c g+sampleTime c.M c.K c.C g ≤ coverRadius c g := by
  have gp := Rat.mul_nonneg (Rat.natCast_nonneg (a := depth c.M c.K c.C)) tp
  rw [sample_eq] at gp
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := c.C)) gp
  unfold coverRadius
  grind

/-- All assumptions here refer to the original metric. The lists may
overlap and need not form a partition. -/
structure Sampling (c : Parameters) (I : Instance V) (x : V) (g β : Rat)
    (w : Guess V) (vs : List V) : Prop where
  fine : w.fine ⊆ vs
  anchors : w.anchors ⊆ vs
  starts : centres w.steps ⊆ vs
  bound : ∀ v ∈ vs, I.d x v ≤ envelope I β
  coarse : ∀ v ∈ w.fine, Cuts.Nearby I (rootRadius g) w.anchors v
  localCover : ∀ z ∈ centres w.steps, ∃ S : List V, S ⊆ w.fine ∧
    Cuts.Chains I (sampleTime c.M c.K c.C g) S ∧
    ∀ v ∈ vs, I.d z v ≤ coverRadius c g →
      Cuts.Nearby I (sampleTime c.M c.K c.C g) S v

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
