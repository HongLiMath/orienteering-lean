import Orienteering.CarveMenu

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
variable {E q d : Nat} {R : Rat}
section
variable {slots : Nat} (e : Trial V) (s : Scales slots (variationFactor q) E)

/-- All choices in this table depend only on the instance and the guessed data. -/
def entries (I : Instance V) (a : V) (d : Nat) (R : Rat) (n : Nat) :=
  let f := e.region s I a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N s.maximum (4*s.budget) E q
  let η := Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R)
  whole f.J e.fixed (onePlan a e.x e.y) (s.cfg R f) η ((spanUnits q:Rat)*R)
    m n (Precision.rounds N m) [job f.J e.fixed] (e.layout s I a d R)

def paths (I : Instance V) (a : V) (d : Nat) (R : Rat) (n : Nat) :=
  (e.entries s I a d R n).map (fun line => line.emit.tail)

end

variable (e : Trial V) (s : Scales 3 (variationFactor q) E)
variable {e s}

theorem Works.path (w : Works I a₀ d R xs n e s)
    (ep : 256 ≤ E) (deep : 32*s.depth ≤ d) (pos : 0 < R) (pn : 1 ≤ n)
    (diam : ∀ z, (e.region s I a₀ d R).J.d e.x z ≤ (spanUnits q:Rat)*R)
    (time : spacing q d R ≤ Scales.tolerance E R)
    (clock : ((e.anchors.length+cutoff (s.cfg R (e.region s I a₀ d R)) e.P:Nat):Rat)*
        spacing q d R ≤ Scales.tolerance E R) :
    let J := (e.region s I a₀ d R).J
    ∃ ys ∈ e.paths s I a₀ d R n,
      reward J e.x e.y xs ≤ reward J e.x e.y ys ∧
      length J e.x e.y ys ≤ 2*length J e.x e.y xs - (I.d a₀ e.y - I.d a₀ e.x) - R/4 := by
  have hp : 0 < E := by omega
  let f := e.region s I a₀ d R
  obtain ⟨walks,h⟩ := w.valid
  obtain ⟨earn,edge⟩ := s.radius_budget deep pos
  let N := f.J.vertices.length
  let js := [job f.J e.fixed]
  have cover : (spanUnits q:Rat)*R ≤ (Precision.ticks N s.maximum (4*s.budget) E q:Rat)*
      Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R) := by
    rw [Precision.balance N s.maximum (4*s.budget) q hp R]
    exact Rat.le_refl
  obtain ⟨p,mem,re,le⟩ := h.menu (js:=js) (K:=s.diameter) (List.mem_singleton_self _)
    cover diam pn (s.mesh_pos pos) rfl edge earn pos ep w.dist (s.exact_mesh R)
    w.cheap (s.diameter_le hp pos) time clock
    (Precision.rates N s.maximum (4*s.budget) (Precision.toll_pos hp pos))
  obtain ⟨ys,eq⟩ := form_whole mem
  refine ⟨ys,List.mem_map.mpr ⟨p,mem,?_⟩,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq] at re
    exact re
  rw [eq] at le
  change length f.J e.x e.y ys + f.J.d a₀ e.x - f.J.d a₀ e.y ≤
    2*(length f.J e.x e.y xs - (f.J.d a₀ e.y - f.J.d a₀ e.x)) - R/4 at le
  rw [← w.aligned]
  unfold f at le
  grind

end Trial

end Orienteering.Discount.Carve
