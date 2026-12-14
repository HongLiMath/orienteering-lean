import Orienteering.CarveMerge
import Orienteering.SeriesNoFlow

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

def onePlan (a₀ x y : V) : Growth.Completion.Plan V :=
  ⟨[],[],fun _ => true,1,a₀,x,y,0,1⟩

def oneLayout (x y : V) (gs : List (Group V)) (links qs : List (V × V)) : Layout V :=
  .win x gs links qs none (.stop y 0)

omit [DecidableEq V] in
theorem groups_eq (x y : V) (gs : List (Group V)) (links qs : List (V × V)) :
    (oneLayout x y gs links qs).groups = gs := by simp [oneLayout,Layout.groups]

omit [DecidableEq V] in
theorem links_eq (x y : V) (gs : List (Group V)) (links qs : List (V × V)) :
    (oneLayout x y gs links qs).transitions = links := by simp [oneLayout,Layout.transitions]

omit [DecidableEq V] in
theorem one_ready (I : Instance V) (fixed : A x)
    (merged : ∀ e, (oneLayout x y gs links qs).possible e → s₀.rep e.1 = s₀.rep e.2) :
    Prepared I A (onePlan a₀ x y) s₀ (oneLayout x y gs links qs) 0 zeroSide zeroSide := by
  refine ⟨rfl,rfl,rfl,fixed,by simp [onePlan],?_,?_,by simp [onePlan],merged⟩
  · rintro ⟨u,v⟩
    exact ⟨[(u,v)],.cons (.nil _),Nat.le_refl _,fun _ _ => rfl,
      by rw [total,total,Rat.add_zero]; exact Rat.le_refl⟩
  refine ⟨I.d a₀,?_,by simp only [onePlan,oneLayout,Layout.progress,Layout.width,Option.getD]; grind⟩
  intro ds _
  refine ⟨Rat.le_refl,?_,by simp [onePlan],by simp [onePlan],by simp [onePlan],
    by simp [onePlan],by simp [onePlan]⟩
  intro u v
  change I.d a₀ v - I.d a₀ u ≤ I.d u v
  have := I.triangle a₀ u v
  grind

theorem one_data (grid : Mix.Grid I A x l r₁ η limit m js)
    (nonneg : 0 ≤ t) (pos : 0 ≤ κ) (pp : 0 < p₀)
    (sv : Service I g α κ n M x y qs es Z A gs links walks)
    (dem : Demand I A Z a₀ x y gs links qs)
    (merged : ∀ e, (oneLayout x y gs links qs).possible e →
      (sample I A l t).rep e.1 = (sample I A l t).rep e.2) :
    Data I A (onePlan a₀ x y) l r₁ η limit t κ α m n p₀ js Z (oneLayout x y gs links qs)
      0 zeroSide zeroSide walks := by
  refine ⟨grid,nonneg,pp,pos,one_ready _ grid.fixed merged,?_,?_,.win dem (.stop _ _),?_,?_⟩
  · rw [groups_eq]; exact sv.apart
  · rw [groups_eq]; exact sv.skip
  · rw [groups_eq]; exact sv.localJobs
  · rw [groups_eq]; exact sv.applies

end Orienteering.Discount.Carve
