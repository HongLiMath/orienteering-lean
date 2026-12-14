import Orienteering.BandAxisAlignment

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

theorem place (c : Parameters) (nn : 0 ≤ s.β) (gp : 0 < s.g)
    (k : 3 ≤ c.K) (kc : c.K ≤ c.C) (bd : (c.C:Rat)*s.g ≤ s.β)
    (L : DP.Labels V) (i j : Nat)
    (sample : Sampling c I s.x s.g s.β w vs)
    (align : Aligned I a s.x s.y s.β w)
    (hit : Contacts I a R s.β (posts s.x s.y w) vs)
    (conn : Connects I w vs ((c.C:Rat)*s.g))
    (axisEq : s.p = coord I a s.x (posts s.x s.y w) s.β (trim c I s.x s.g s.β w)) :
    let J := localMetric I L i j a s.x (posts s.x s.y w) s.β nn (trim c I s.x s.g s.β w)
    let t := sampleTime c.M c.K c.C s.g
    let κ := (c.K:Rat)*s.g
    let α := (c.C:Rat)*s.g
    let d := board s J w
    PartsFit J w.fixed w.anchors s.p s.g κ α n d es →
    total (metric J) d.transitions ≤ α ∧
    ∃ walks, Placement J w.fixed (plan s J w) d s.g t (rootRadius s.g) κ α s.β
        (feeL s.x s.β) (feeR s.y s.β) w.anchors walks n ∧
      Batch.Contained (d.groups.flatMap walks) es := by
  intro J t κ α d parts
  obtain ⟨tp,kp,narrow,rp,_,span,_⟩ := room gp k kc bd
  have keep := sample.keeps tp kp
  let f := trim c I s.x s.g s.β w
  let K := baseMetric I L i j s.x f
  let p := axis I a s.x f
  have lp : ∀ u v, p v - p u ≤ K.d u v := axis_lip I a s.x f
  have ax : s.p = project K p s.x (posts s.x s.y w) s.β := axisEq
  have eq : J = Carve.Band.Boundary.common K p s.x (posts s.x s.y w) s.β nn := rfl
  have lip (u v : V) : s.p v - s.p u ≤ J.d u v := by
    rw [ax]
    exact project_lip (I := K) (x := s.x) (zs := posts s.x s.y w) nn lp u v
  have held (z : V) (m : z ∈ vs) : mask K p (posts s.x s.y w) s.β z := retained hit keep m s.x
  have props := align.changed sample.starts sample.anchors keep hit
  rw [← axisEq] at props
  obtain ⟨ord,sep⟩ := props
  obtain ⟨fit,walks,sol⟩ := parts.serve s.a lip
  obtain ⟨merged,cost⟩ := sample.links_safe nn gp k kc bd L i j hit conn
  have linksEq : d.transitions = links w.steps := transition_eq s J w
  have st := sample.anchors align.first
  have geometry := price_geometry nn lp ax eq (held _ st)
    (fun _ m => held _ (sample.anchors (align.pins m))) ord
  refine ⟨by rw [linksEq]; exact cost,walks,?_,sol.inside⟩
  refine ⟨align.start.trans (first_eq s J w).symm,(last_eq s J w).symm,rfl,
    fixedAnchor align.first,align.pinned J,realized nn ax eq,⟨s.p,geometry⟩,
    groups_side sep lip span sol.loc,?_,sample.samples nn tp kp narrow rp L i j hit st rfl sol.loc,
    sol.apart,sol.skip,fit,sol.loc,sol.comp,sol.margin⟩
  intro e m
  rw [linksEq] at m
  refine ⟨merged e m,link_free sep lip (conn.ends _ m).1 ?_⟩
  have le : J.d e.1 e.2 ≤ (c.C:Rat)*s.g :=
    Rat.le_trans (one_le _ (f := metric J) (fun _ _ => J.nonneg _ _) m) cost
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
