import Orienteering.BandAxisFit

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

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

variable {ps : List (Part V)} {bs : Pairs V} {o : List V}

theorem Windows.merged (h : Windows c I a x y g vs bs w.steps es n)
    (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*g ≤ β) (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β us vs) (sample : Sampling c I x g β w vs) :
    Cuts.Covered (localMetric I L i j a x us β nn (trim c I x g β w)) w.fixed
      (sampleTime c.M c.K c.C g) es := by
  obtain ⟨tp,kp,narrow,_,_,_,cap⟩ := room gp k kc bd
  have big : 2*g ≤ coverRadius c g := by
    have km := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.le_trans k kc)) (Rat.le_of_lt gp)
    grind
  intro e m
  obtain ⟨l,r,z,mz,dl,dr⟩ := h.contents.2.2.2 e m
  exact sample.together nn tp kp narrow L i j hit mz l r (Rat.le_trans dl big) (Rat.le_trans dr big)

theorem Windows.prepare (h : Windows c I a s.x s.y s.g vs (gaps w.steps) w.steps es n)
    (dh : s.D = c.D) (hh : s.H = c.H)
    (nn : 0 ≤ s.β) (gp : 0 < s.g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*s.g ≤ s.β) (L : DP.Labels V) (i j : Nat)
    (sample : Sampling c I s.x s.g s.β w vs)
    (hit : Contacts I a R s.β (posts s.x s.y w) vs)
    (ord : Ordered (I.d a) s.x s.y (posts s.x s.y w) (gaps w.steps) s.β)
    (first : s.x = beginAt s.y w.steps) (mark : mandatory s.x s.y w ⊆ w.anchors)
    (cost : total (metric I) (links w.steps) ≤ (c.C:Rat)*s.g)
    (ax : s.p = coord I a s.x (posts s.x s.y w) s.β (trim c I s.x s.g s.β w)) :
    let J := localMetric I L i j a s.x (posts s.x s.y w) s.β nn (trim c I s.x s.g s.β w)
    let t := sampleTime c.M c.K c.C s.g
    let κ := (c.K:Rat)*s.g
    let α := (c.C:Rat)*s.g
    let d := board s J w
    d.units + d.transitions.length ≤ n ∧ total (metric J) d.transitions ≤ α ∧
    ∃ walks, Placement J w.fixed (plan s J w) d s.g t (rootRadius s.g) κ α s.β
        (feeL s.x s.β) (feeR s.y s.β) w.anchors walks (I.vertices.length+1) ∧
      Batch.Contained (d.groups.flatMap walks) es := by
  intro J t κ α d
  obtain ⟨tp,kp,_⟩ := room gp k kc bd
  have ok := preserve nn L i j hit ord (sample.keeps tp kp)
  rw [← ax] at ok
  obtain ⟨align,pins⟩ := h.aligned hit ord first mark
  obtain ⟨fit,size⟩ := h.fit dh hh ok pins
  exact ⟨size,place c nn gp k kc bd L i j sample align hit ⟨cost,h.contents.2.2.1⟩ ax fit⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
