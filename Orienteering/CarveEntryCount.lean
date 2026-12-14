import Orienteering.CarveMenuCount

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

open Growth.Completion.Restricted.Series.Landmarks
namespace Trial
variable {E q d : Nat} {R : Rat} (e : Trial V) (s : Scales 3 (variationFactor q) E)

variable {e s}

theorem Works.line_count (w : Works I a₀ d R xs n e s)
    (ep : 256 ≤ E) (deep : 32*s.depth ≤ d) (pos : 0 < R) (pn : 1 ≤ n)
    (diam : ∀ z, (e.region s I a₀ d R).J.d e.x z ≤ (spanUnits q:Rat)*R)
    (time : spacing q d R ≤ Scales.tolerance E R)
    (clock : ((e.anchors.length+cutoff (s.cfg R (e.region s I a₀ d R)) e.P:Nat):Rat)*
        spacing q d R ≤ Scales.tolerance E R) :
    (e.paths s I a₀ d R n).length ≤
      Precision.lineBound s.maximum s.budget s.diameter E q I.vertices.length := by
  rw [paths,List.length_map]
  have hp : 0 < E := by omega
  let f := e.region s I a₀ d R
  obtain ⟨walks,h⟩ := w.valid
  obtain ⟨earn,edge⟩ := s.radius_budget deep pos
  let N := f.J.vertices.length
  have cover : (spanUnits q:Rat)*R ≤ (Precision.ticks N s.maximum (4*s.budget) E q:Rat)*
      Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R) := by
    rw [Precision.balance N s.maximum (4*s.budget) q hp R]
    exact Rat.le_refl
  exact h.menu_count (K:=s.diameter)
    cover diam pn (s.mesh_pos pos) rfl edge earn pos ep w.dist (s.exact_mesh R)
    w.cheap (s.diameter_le hp pos) time clock
    (Precision.rates N s.maximum (4*s.budget) (Precision.toll_pos hp pos))

end Trial

end Orienteering.Discount.Carve
