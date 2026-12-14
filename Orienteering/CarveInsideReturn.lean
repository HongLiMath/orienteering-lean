import Orienteering.CarveInside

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
variable {E q d slots : Nat} {R : Rat} (e : Trial V) (s : Scales slots (variationFactor q) E)

variable {e s}
theorem recover_nets (c : Chart V) (net : Nets c.metric (spacing q d R) (s.spacing₂ R)
    (route e.x e.y xs) e.S e.P)
    (near : ∀ z ∈ route e.x e.y xs, c.I.d c.x z ≤ c.B)
    (ys : List V)
    (pay : let J := (e.region s c.metric c.a d R).J
           reward J e.x e.y xs ≤ reward J e.x e.y ys ∧
           length J e.x e.y ys ≤ 2*length J e.x e.y xs -
              (c.metric.d c.a e.y - c.metric.d c.a e.x) - δ) :
    let zs := e.recover s c d R ys
    reward c.I e.x e.y xs ≤ reward c.I e.x e.y zs ∧
    length c.I e.x e.y zs ≤ 2*length c.I e.x e.y xs -
      (c.metric.d c.a e.y - c.metric.d c.a e.x) - δ := by
  let f := e.region s c.metric c.a d R
  have cov {v : V} (mv : v ∈ route e.x e.y xs) : f.covered v := f.covers net mv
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

namespace Scales
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}

theorem inside_returned {rs : List (Node V (subdivisions s.fineDepth) × Node V (subdivisions s.fineDepth))} (ep : 256 ≤ E) (pos : 0 < R)
    {e : Trial (Node V (subdivisions s.fineDepth))}
    (me : e ∈ s.trials I s.fineDepth) (left : e.x = .inl x) (right : e.y = .inl y)
    (ok : let n := subdivisions s.fineDepth
          let c := clip (subdivide I n) (.inl a₀) e.x q R
          Trial.Inside c.metric (.inl a₀) s.fineDepth R (via n x y xs) (hops I n) e s rs δ ∧
          (∀ z ∈ route e.x e.y (via n x y xs), c.I.d c.x z ≤ c.B) ∧
          c.metric.d c.a e.y - c.metric.d c.a e.x = I.d a₀ y - I.d a₀ x) :
    ∃ w ∈ s.library I a₀ R x y,
      reward I x y xs ≤ reward I x y w ∧
      length I x y w ≤ 2*length I x y xs - (I.d a₀ y - I.d a₀ x) - δ := by
  let d := s.fineDepth
  let n := subdivisions d
  let J := subdivide I n
  let c := clip J (.inl a₀) e.x q R
  have hp : 0 < E := by omega
  obtain ⟨work,near,align⟩ := ok
  obtain ⟨time,clock⟩ := s.at_time hp pos me (e.region s c.metric c.a d R)
  have diam := s.local_diameter hp s.deep pos J (.inl a₀) e.x e.S e.x
  obtain ⟨count,ys,mem,pay⟩ := work.path ep s.deep pos (hops_pos I x n) diam time clock
  let zs := e.recover s c d R ys
  obtain ⟨_,dat⟩ := work.valid
  obtain ⟨re,le⟩ := Trial.recover_nets (s:=s) (e:=e) c dat.nets near ys pay
  change reward J e.x e.y (via n x y xs) ≤ reward J e.x e.y zs at re
  change length J e.x e.y zs ≤ 2*length J e.x e.y (via n x y xs) -
    (c.metric.d c.a e.y - c.metric.d c.a e.x) - δ at le
  rw [align,left,right] at le
  rw [left,right] at re
  unfold J at re le
  rw [via_reward] at re
  rw [via_length] at le
  obtain ⟨cost,gain⟩ := restore_any I n x y zs
  have enough : (s.outputs I a₀ s.fineDepth R e).length ≤ s.outputBound I.vertices.length := by
    rw [outputs,List.length_map]
    have eq : c.metric.vertices.length = nodes n I.vertices.length := all_length I n
    rw [eq] at count
    exact count
  let w := zs.filterMap restore
  refine ⟨tidy x y w,List.mem_flatMap.mpr ⟨e,me,?_⟩,
    Rat.le_trans (Rat.le_trans re gain) (tidy_reward ..),
    Rat.le_trans (shortcut_length I _ _ (tidy_sublist ..)) (Rat.le_trans cost le)⟩
  rw [if_pos ⟨left,right⟩,retainedPaths,List.take_of_length_le enough]
  exact List.mem_map.mpr ⟨w,List.mem_map.mpr ⟨ys,mem,rfl⟩,rfl⟩

end Scales

end Orienteering.Discount.Carve
