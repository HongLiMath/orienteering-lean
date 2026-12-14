import Orienteering.BandArrivalPremium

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
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {T : List V} {gs : List (Frame V)}

theorem path_price_le (hist : History J A l fs s) (x y : V) (xs : List V) :
    prices fs (fun D => Prune.Path.count D (steps x y xs)) ≤ length J x y xs := by
  induction xs generalizing x with
  | nil =>
    have eq : (fun D => Prune.Path.count D (steps x y [])) = across x y := by
      funext D
      simp [Prune.Path.count,steps,total,across,Rat.add_zero]
    rw [eq]
    exact hist.feasible x y
  | cons z zs ih =>
    have eq : (fun D => Prune.Path.count D (steps x y (z::zs))) =
        fun D => across x z D + Prune.Path.count D (steps z y zs) := by rfl
    rw [eq,Cuts.prices_add,length]
    have h := hist.feasible x z
    specialize ih z
    grind

/-- To charge a cell missing both pins the suffix must first enter the
cell and then exit. The price separating the endpoints is disjoint. -/
theorem tail_length (hist : History J A l fs s) (first : v ∈ K) (last : y ∈ K)
    (cover : ∀ w ∈ T, w ∈ K ∨ w ∈ back) :
    prices fs (across v y) + 2*prices fs (only T K) ≤ length J v y back := by
  have le (D : Prune.Region V) :
      across v y D + only T K D + only T K D ≤ Prune.Path.count D (steps v y back) := by
    unfold only
    split
    · next h =>
      obtain ⟨w,mw,hit⟩ := h.1
      have no : ∀ z ∈ K, ¬ D z := fun z m d => h.2 ⟨z,m,d⟩
      have mem := (cover w mw).resolve_left (fun m => no w m hit)
      have inside : vertices v y back w := List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl mem)))
      have hv := no v first
      have hy := no y last
      have a := Prune.Path.detour D (by grind : D v ↔ D y) inside (by grind)
      change indicator D (v,y) + 1 + 1 ≤ _
      simp only [indicator,if_pos (show D v ↔ D y by grind)]
      grind
    · rw [Rat.add_zero,Rat.add_zero]
      exact end_crossing D v y back
  have h := Rat.le_trans (Cuts.prices_le hist le) (path_price_le hist v y back)
  rw [Cuts.prices_add,Cuts.prices_add] at h
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
