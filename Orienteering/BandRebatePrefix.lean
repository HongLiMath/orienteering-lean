import Orienteering.BandRebateDetail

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
namespace Rebate
open Classical
noncomputable section
variable {D : Prune.Region V} {d : List V × V}

def prefixCost (J : Instance V) (old : List V) (l : Rat) (u : V) (pre : List V) :=
  detour J u pre - 4*l*(value J (old++pre) - value J old)

/-- The first vertex of the crossing step is excluded. This is an
identity even if the right walk revisits old survivors. -/
theorem prefix_exact (J : Instance V) (l : Rat) (xs : List V) (base : u ∈ xs)
    (keep : ∀ w, onPath H w → w ∈ xs) (m : (F,G) ∈ loop H u front) :
    ∃ pre v tail, front = pre ++ v::tail ∧ netCost J xs l H F = prefixCost J xs l u pre := by
  obtain ⟨pre,v,tail,eq,dist,vis⟩ := loop_detail J m
  refine ⟨pre,v,tail,eq,?_⟩
  have same (w : V) : w ∈ Prefix.unionList F xs ↔ w ∈ xs++pre := by
    rw [Prefix.union_mem,List.mem_append]
    specialize vis w
    specialize keep w
    grind
  have val : seen J xs F = value J (xs++pre) :=
    Rat.le_antisymm (value_mono J fun w => (same w).mp)
      (value_mono J fun w => (same w).mpr)
  unfold netCost prefixCost
  rw [dist,val]
  grind

def prefixPeak (J : Instance V) (old : List V) (l : Rat) (u : V) (front : List V) :=
  (List.range front.length).foldr
    (fun i t => max (prefixCost J old l u (front.take i)) t) (0:Rat)

omit [DecidableEq V] in
private theorem fold_max {α : Type} (f : α → Rat) {is : List α} {i : α}
    (m : i ∈ is) : f i ≤ is.foldr (fun j t => max (f j) t) 0 := by
  induction is with
  | nil => contradiction
  | cons a is ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp m with rfl|m
    · change f _ ≤ if f _ ≤ _ then _ else _
      split <;> grind
    have b := ih m
    change _ ≤ if f a ≤ _ then _ else _
    split <;> grind

theorem peak_bound (J : Instance V) (l : Rat) (xs : List V) (base : u ∈ xs)
    (keep : ∀ w, onPath H w → w ∈ xs) (m : (F,G) ∈ loop H u front) :
    netCost J xs l H F ≤ prefixPeak J xs l u front := by
  obtain ⟨pre,v,tail,eq,pay⟩ := prefix_exact J l xs base keep m
  have h : pre.length ∈ List.range front.length := by simp [eq]
  have le := fold_max (fun i => prefixCost J xs l u (front.take i)) h
  dsimp only at le
  rw [show front.take pre.length = pre by rw [eq,List.take_left]] at le
  rw [pay]
  exact le

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
