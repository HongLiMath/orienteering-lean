import Orienteering.BandPrefixRecords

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

def introduced (H C : Pairs V) (anchors : List V) (D : Prune.Region V) :=
  hits (onPath C) D ∧ ¬ hits (onPath H) D ∧ ¬ hits (members anchors) D

def first (H C : Pairs V) (anchors : List V) (D : Prune.Region V) : Rat :=
  if introduced H C anchors D then 1 else 0

omit [DecidableEq V] in
theorem touches (H C : Pairs V) (D : Prune.Region V) :
    hits (onPath (H ++ C)) D ↔ hits (onPath H) D ∨ hits (onPath C) D := by
  constructor
  · rintro ⟨z,⟨e,m,h⟩,k⟩
    rcases List.mem_append.mp m with a|b
    · exact .inl ⟨z,⟨e,a,h⟩,k⟩
    exact .inr ⟨z,⟨e,b,h⟩,k⟩
  rintro (⟨z,⟨e,m,h⟩,k⟩|⟨z,⟨e,m,h⟩,k⟩)
  · exact ⟨z,⟨e,List.mem_append.mpr (.inl m),h⟩,k⟩
  exact ⟨z,⟨e,List.mem_append.mpr (.inr m),h⟩,k⟩

omit [DecidableEq V] in
theorem union_unit (H C : Pairs V) (anchors : List V) :
    unit (H++C) anchors = fun D => unit H anchors D + first H C anchors D := by
  funext D
  unfold unit first
  have eq : Growth.Completion.credit (H++C) anchors D ↔ Growth.Completion.credit H anchors D ∨ introduced H C anchors D := by
    unfold Growth.Completion.credit introduced
    rw [touches]
    grind
  have apart : ¬ (Growth.Completion.credit H anchors D ∧ introduced H C anchors D) :=
    fun h => h.2.2.1 h.1.1
  split <;> split <;> split <;> grind

theorem union_price (fs : List (Frame V)) (H C : Pairs V) (anchors : List V) :
    prices fs (unit (H++C) anchors) = prices fs (unit H anchors) +
      prices fs (first H C anchors) := by
  rw [union_unit,Growth.Cuts.prices_add]

theorem extra_exact (J : Instance V) (fs : List (Frame V)) (H C : Pairs V) (anchors : List V) :
    charge J fs anchors (H++C)-charge J fs anchors H =
    total (metric J) C - 4*prices fs (first H C anchors) := by
  unfold charge
  rw [total_append,union_price]
  grind

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
