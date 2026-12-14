import Orienteering.BandAxisAugment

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

variable (h : Sampling c I x g β w vs)

include h in
omit [DecidableEq V] in
theorem Sampling.keeps (tp : 0 ≤ sampleTime c.M c.K c.C g) (kp : 0 ≤ (c.K:Rat)*g) :
    ∀ z ∈ vs, trim c I x g β w z := by
  intro v m
  refine (trim_iff ..).mpr ⟨h.bound v m,?_⟩
  intro u mu le
  obtain ⟨S,sub,_,cover⟩ := h.localCover u mu
  obtain ⟨r,mr,dr⟩ := cover v m (Rat.le_trans (by unfold reach at le; unfold buffer; grind) (cover_le tp))
  exact ⟨_,sub mr,dr⟩

include h in
omit [DecidableEq V] in
theorem Sampling.net (tp : 0 ≤ sampleTime c.M c.K c.C g) :
    ∀ z ∈ centres w.steps, ∃ S : List V, S ⊆ w.fine ∧
      Cuts.Chains I (sampleTime c.M c.K c.C g) S ∧
      ∀ v ∈ w.fine, I.d z v ≤ 4*g+(c.K:Rat)*g+buffer c g+sampleTime c.M c.K c.C g →
        v ∈ S := by
  intro z mz
  obtain ⟨S,sub,chain,cover⟩ := h.localCover z mz
  obtain ⟨sub',chain',contains⟩ := extend_samples tp sub chain
  exact ⟨_,sub',chain',fun v m d => contains v m (cover v (h.fine m) (Rat.le_trans d (cover_le tp)))⟩

include h in
theorem Sampling.on_route : ∀ z, w.fixed z = true → z ∈ vs := by
  intro z marked
  have m : z ∈ w.anchors ++ w.fine := of_decide_eq_true marked
  exact (List.mem_append.mp m).elim (fun u => h.anchors u) (fun u => h.fine u)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
