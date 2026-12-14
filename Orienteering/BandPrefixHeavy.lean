import Orienteering.BandPrefixFar

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

/-- If the reward outside a vertex is too small, every view that
crosses the target deletes this vertex. This test counts each prize
once, including in a walk that revisits the vertex. -/
def exceptValue (J : Instance V) (v : V) :=
  value J (J.vertices.filter fun w => decide (w ≠ v))

theorem identified {d : List V × V} (need : exceptValue J v < goal)
    (enough : goal ≤ value J [v]) (lo : lower J d < goal) (hi : goal ≤ value J d.1) :
    d.2 = v ∧ lower J d ≤ exceptValue J v := by
  have mem : v ∈ d.1 := by
    apply Classical.byContradiction
    intro no
    apply Rat.not_le.mpr need
    refine Rat.le_trans hi (value_mono J ?_)
    intro z mz
    exact List.mem_filter.mpr ⟨J.complete z,decide_eq_true (by rintro rfl; contradiction)⟩
  have eq : d.2 = v := by
    apply Classical.byContradiction
    intro ne
    apply Rat.not_le.mpr lo
    refine Rat.le_trans enough (value_mono J ?_)
    intro z mz
    obtain rfl := List.mem_singleton.mp mz
    exact List.mem_filter.mpr ⟨mem,decide_eq_true (Ne.symm ne)⟩
  refine ⟨eq,value_mono J ?_⟩
  intro z mz
  exact List.mem_filter.mpr ⟨J.complete z,by rw [←eq]; exact (List.mem_filter.mp mz).2⟩

theorem mandatory_fee {d : List V × V} (pos : 0 ≤ l)
    (need : exceptValue J v < goal) (enough : goal ≤ value J [v])
    (lo : lower J d < goal) (hi : goal ≤ value J d.1) (front : List V) (u x y : V)
    (I : Instance V) :
    leafFee I J x y u l front d ≤ 4*l*(exceptValue J v-reward I x y [])+
      prior J u front+2*min (J.d x v) (J.d y v) := by
  obtain ⟨eq,le⟩ := identified need enough lo hi
  have mul := Rat.mul_le_mul_of_nonneg_left
    (show lower J d-reward I x y [] ≤ exceptValue J v-reward I x y [] by grind) pos
  rw [leafFee,nearLeaf,eq]
  grind

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
