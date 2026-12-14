import Orienteering.CarveRestore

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

def recover (c : Chart V) (d : Nat) (R : Rat) (ys : List V) :=
  (ys.map (e.region s c.metric c.a d R).image).map c.point

end

variable (e : Trial V) (s : Scales 3 (variationFactor q) E)
variable {e s}
theorem Works.recover (c : Chart V) (w : Works c.metric c.a d R xs n e s)
    (near : ∀ z ∈ route e.x e.y xs, c.I.d c.x z ≤ c.B)
    (ys : List V)
    (pay : let J := (e.region s c.metric c.a d R).J
           reward J e.x e.y xs ≤ reward J e.x e.y ys ∧
           length J e.x e.y ys ≤ 2*length J e.x e.y xs -
              (c.metric.d c.a e.y - c.metric.d c.a e.x) - R/4) :
    let zs := e.recover s c d R ys
    reward c.I e.x e.y xs ≤ reward c.I e.x e.y zs ∧
    length c.I e.x e.y zs ≤ 2*length c.I e.x e.y xs -
      (c.metric.d c.a e.y - c.metric.d c.a e.x) - R/4 := by
  let f := e.region s c.metric c.a d R
  obtain ⟨_,h⟩ := w.valid
  have cov {v : V} (mv : v ∈ route e.x e.y xs) : f.covered v := f.covers h.nets mv
  have eq : Agrees c.I f.J (route e.x e.y xs) := fun u mu v mv =>
    (f.same (cov mu) (cov mv)).trans (c.same (near u mu) (near v mv))
  have val : ∀ z ∈ route e.x e.y xs, f.J.w z = c.I.w z := by
    intro z mz
    rw [f.value (cov mz)]
    change (if c.retain z then c.I.w z else 0) = _
    exact if_pos (decide_eq_true (near z mz))
  have me : e.y ∈ route e.x e.y xs := by simp [route]
  have dist (u v : V) : c.I.d (c.point (f.image u)) (c.point (f.image v)) ≤ f.J.d u v :=
    Rat.le_trans (c.below _ _) (f.longer u v)
  have paid (v : V) (m : 0 < f.J.w v) : c.point (f.image v) = v ∧ f.J.w v = c.I.w v := by
    obtain ⟨_,same,charge⟩ := f.charged v m
    rw [same,charge]
    change f.J.w v = (if c.retain v then c.I.w v else 0) at charge
    rw [charge] at m
    change c.point v = v ∧ (if c.retain v then c.I.w v else 0) = c.I.w v
    split
    · rename_i hv
      exact ⟨c.inside (of_decide_eq_true hv),rfl⟩
    · rename_i hv
      rw [if_neg hv] at m
      exact False.elim (Rat.lt_irrefl m)
  let p := fun u => c.point (f.image u)
  have id (v : V) (mv : v ∈ route e.x e.y xs) : p v = v := by
    simp only [p,f.here (cov mv),c.inside (near v mv)]
  have le := back_length (I:=c.I) (J:=f.J) p dist e.x e.y ys
  have re := back_reward (I:=c.I) (J:=f.J) p rfl paid e.x e.y ys
  rw [id _ (.head _),id _ me] at le re
  have map : e.recover s c d R ys = ys.map p := List.map_map
  obtain ⟨r,l⟩ := pay
  rw [same_length eq] at l
  rw [same_reward (I:=c.I) (J:=f.J) rfl val] at r
  dsimp only
  rw [map]
  exact ⟨Rat.le_trans r re,Rat.le_trans le l⟩

end Trial

end Orienteering.Discount.Carve
