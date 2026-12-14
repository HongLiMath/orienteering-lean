import Orienteering.BandAxisSides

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
theorem Sampling.together (nn : 0 ≤ β) (tp : 0 ≤ sampleTime c.M c.K c.C g)
    (kp : 0 ≤ (c.K:Rat)*g) (narrow : 2*sampleTime c.M c.K c.C g ≤ 10*β)
    (L : DP.Labels V) (i j : Nat) (hit : Contacts I a R β us vs)
    (mz : z ∈ centres w.steps)
    (mu : u ∈ vs) (mv : v ∈ vs) (du : I.d z u ≤ coverRadius c g)
    (dv : I.d z v ≤ coverRadius c g) :
    Cuts.Together (localMetric I L i j a x us β nn (trim c I x g β w))
      w.fixed (sampleTime c.M c.K c.C g) u v := by
  let J := localMetric I L i j a x us β nn (trim c I x g β w)
  let t := sampleTime c.M c.K c.C g
  have keep := h.keeps tp kp
  obtain ⟨S,sub,chain,allS⟩ := h.localCover z mz
  have short (u : V) (m : u ∈ S) (v : V) (n : v ∈ vs) (le : I.d u v ≤ 2*t) :
      J.d u v = I.d u v :=
    short_original (x := x) nn L i j hit keep (h.fine (sub m)) n (Rat.le_trans le narrow)
  have path : Cuts.Chains J t S := transfer_chain tp chain (by
    intro u m v n le
    rw [short u m v (h.fine (sub n)) le]
    exact le)
  have near (b : V) (mb : b ∈ vs) (d : I.d z b ≤ coverRadius c g) :
      Cuts.Nearby J t S b := by
    obtain ⟨u,m,le⟩ := allS b mb d
    refine ⟨u,m,?_⟩
    rw [short u m b mb (by unfold t; grind)]
    exact le
  exact path.near (fun _ m => fixedSample (sub m)) (near _ mu du) (near _ mv dv)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
