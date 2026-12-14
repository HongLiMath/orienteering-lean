import Orienteering.BandAxisRetain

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
theorem Sampling.samples (nn : 0 ≤ β) (tp : 0 ≤ sampleTime c.M c.K c.C g)
    (kp : 0 ≤ (c.K:Rat)*g) (narrow : 2*sampleTime c.M c.K c.C g ≤ 10*β)
    (rp : rootRadius g ≤ 10*β) (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β us vs) (start : x ∈ vs) (sg : s.g = g) :
    let J := localMetric I L i j a x us β nn (trim c I x g β w)
    let d := board s J w
    (∀ j ∈ d.groups, Local J w.fixed w.anchors ((c.K:Rat)*g) α j) →
    Samples J w.fixed d (sampleTime c.M c.K c.C g) (rootRadius g) (buffer c g) w.anchors := by
  intro J d loc
  have keep := h.keeps tp kp
  refine local_net tp sg loc ?_ ?_ ?_ ?_ (h.net tp)
  · intro u mu v mv le
    have eq : J.d u v = I.d u v :=
      short_original (x := x) nn L i j hit keep (h.fine mu) (h.fine mv) (Rat.le_trans le narrow)
    rw [eq]
    exact le
  · intro z mz v mv
    have bd := lower_distance I L i j a x us nn (trim c I x g β w) z v
    rw [rep_eq hit keep (h.starts mz),rep_eq hit keep (h.fine mv)] at bd
    exact bd
  · intro v mv
    obtain ⟨u,mu,le⟩ := h.coarse v mv
    have eq : J.d u v = I.d u v :=
      short_original (x := x) nn L i j hit keep (h.anchors mu) (h.fine mv) (Rat.le_trans le rp)
    exact ⟨u,mu,by rw [eq]; exact le⟩
  exact fun _ m _ ok => nearby nn (by grind) L i j hit start keep h.fine h.starts sg m ok

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
