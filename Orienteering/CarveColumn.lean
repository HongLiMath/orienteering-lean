import Orienteering.CarveRates
import Orienteering.SeriesSelection
import Orienteering.SeriesForms

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}


omit [DecidableEq V] in
theorem single_pick {col : Column V} (ok : Coherent (grid js limit η m) (top limit js) ε col)
    (nn : 0 ≤ ε) :
    ∃ l r, Consecutive (grid js limit η m) l r ∧
      ∃ e ∈ col.lines, col.target ≤ e.credit ∧ e.cost ≤ col.base + ε := by
  have all : ∀ w ∈ [col], Coherent (grid js limit η m) (top limit js) ε w := by
    simpa only [List.mem_singleton, forall_eq] using ok
  obtain ⟨l,r,pair,es,sel,re,le⟩ := choose_stage all (quota:=col.target)
    (by simp [total,Rat.add_zero]) nn (res := col.base + ε) (by simp [total,Rat.add_zero,Rat.le_refl])
  change DP.Selection [col.atPair l r] es at sel
  cases sel with
  | cons me tail =>
    cases tail
    exact ⟨l,r,pair,_,me,by simpa only [DP.score,total,Rat.add_zero] using re,
      by simpa only [DP.cost,total,Rat.add_zero] using le⟩

end Orienteering.Discount.Carve
