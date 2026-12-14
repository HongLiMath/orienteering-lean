import Orienteering.BandAxisLinks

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

theorem room (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C) (bd : (c.C:Rat)*g ≤ β) :
    let t := sampleTime c.M c.K c.C g
    let κ := (c.K:Rat)*g
    0 ≤ t ∧ 0 ≤ κ ∧ 2*t ≤ 10*β ∧ rootRadius g ≤ 10*β ∧
    0 ≤ buffer c g ∧ 4*g+κ+buffer c g ≤ 4*β ∧ (c.C:Rat)*g ≤ coverRadius c g := by
  obtain ⟨tp,rp,ap,le,small,earn,_⟩ := spacing c.M gp k kc
  have km := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k) (Rat.le_of_lt gp)
  dsimp only
  unfold coverRadius buffer
  grind

variable (h : Sampling c I x g β w vs)
include h in
theorem Sampling.links_safe (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K)
    (kc : c.K ≤ c.C) (bd : (c.C:Rat)*g ≤ β)
    (L : DP.Labels V) (i j : Nat) (hit : Contacts I a R β us vs)
    (conn : Connects I w vs ((c.C:Rat)*g)) :
    let J := localMetric I L i j a x us β nn (trim c I x g β w)
    let t := sampleTime c.M c.K c.C g
    Cuts.Covered J w.fixed t (links w.steps) ∧
    total (metric J) (links w.steps) ≤ (c.C:Rat)*g := by
  intro J t
  obtain ⟨tp,kp,narrow,_,_,_,cap⟩ := room gp k kc bd
  have keep := h.keeps tp kp
  constructor
  · intro e m
    obtain ⟨mz,mv⟩ := conn.ends _ m
    refine h.together nn tp kp narrow L i j hit mz (h.starts mz) mv ?_
      (Rat.le_trans (conn.short m) cap)
    rw [I.diag]
    exact Rat.le_trans (Rat.mul_nonneg (Rat.natCast_nonneg (a := c.C)) (Rat.le_of_lt gp)) cap
  apply Rat.le_trans _ conn.cost
  suffices eq : total (metric J) (links w.steps) = total (metric I) (links w.steps) by
    rw [eq]; exact Rat.le_refl
  apply congr_total
  intro e m
  obtain ⟨mz,mv⟩ := conn.ends _ m
  have d := conn.short m
  exact short_original (x := x) nn L i j hit keep (h.starts mz) mv (by grind)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
