import Orienteering.BandAxisNearby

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

theorem fixedAnchor (m : v ∈ w.anchors) : w.fixed v :=
  decide_eq_true (List.mem_append.mpr (.inl m))

theorem fixedSample (m : v ∈ w.fine) : w.fixed v :=
  decide_eq_true (List.mem_append.mpr (.inr m))

/-- Use the same fine chain for the entire neighborhood of a job.
Only distances between listed vertices have to be checked. -/
theorem local_net (tp : 0 ≤ t) (sg : s.g = g)
    (loc : ∀ j ∈ (board s J w).groups, Local J w.fixed w.anchors κ α j)
    (short : ∀ u ∈ w.fine, ∀ v ∈ w.fine, I.d u v ≤ 2*t → J.d u v ≤ 2*t)
    (long : ∀ z ∈ centres w.steps, ∀ v ∈ w.fine, I.d z v ≤ J.d z v)
    (course : ∀ v ∈ w.fine, Cuts.Nearby J rad w.anchors v)
    (cover : ∀ j ∈ (board s J w).groups, ∀ v,
      around J limit j v → Cuts.Nearby J t w.fine v)
    (net : ∀ z ∈ centres w.steps, ∃ S : List V, S ⊆ w.fine ∧ Cuts.Chains I t S ∧
      ∀ v ∈ w.fine, I.d z v ≤ 4*g + κ + limit + t → v ∈ S) :
    Samples J w.fixed (board s J w) t rad limit w.anchors := by
  refine ⟨fun _ m => fixedAnchor m,?_⟩
  intro e me
  have h := (loc e me).hub s.x
  obtain ⟨z,mz,d⟩ := near_centre me h.allowed
  rw [sg] at d
  obtain ⟨S,sub,chain,allS⟩ := net z mz
  refine ⟨S,transfer_chain tp chain (fun _ l _ r => short _ (sub l) _ (sub r)),
    fun _ m => fixedSample (sub m),fun _ m => course _ (sub m),?_⟩
  intro v r
  obtain ⟨u,mu,du⟩ := cover e me v r
  obtain ⟨b,mb,db⟩ := r
  refine ⟨u,allS u mu (Rat.le_trans (long _ mz _ mu) ?_),du⟩
  have d₁ := h.diam _ _ h.allowed mb
  have d₂ := J.triangle z (hubAt s.x e) b
  have d₃ := J.triangle z b v
  have d₄ := J.triangle z v u
  rw [J.symm v u] at d₄
  have := J.nonneg (hubAt s.x e) b
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
