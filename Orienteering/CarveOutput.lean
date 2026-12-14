import Orienteering.CarveRecover
import Orienteering.CarveBound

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

namespace Scales
variable {E q d : Nat} {R : Rat} {vs : List V}
section
variable {slots : Nat} (s : Scales slots (variationFactor q) E)


/-- Return every internal list to the input metric. The trial and the radius are
enumerated by the algorithm, whereas the witness path is only used in proofs. -/
def outputs (I : Instance V) (a : V) (d : Nat) (R : Rat)
    (e : Trial (Node V (subdivisions d))) : List (List V) :=
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  (e.paths s c.metric c.a d R (hops I n)).map
    fun ys => (e.recover s c d R ys).filterMap restore

omit [DecidableEq V] in
theorem hops_pos (I : Instance V) (v : V) (n : Nat) : 1 ≤ hops I n :=
  Nat.mul_pos (List.length_pos_of_mem (I.complete v)) (Nat.succ_pos _)

end

variable (s : Scales 3 (variationFactor q) E)
theorem returned (ep : 256 ≤ E) (pos : 0 < R)
    {e : Trial (Node V (subdivisions s.fineDepth))}
    (me : e ∈ s.trials I s.fineDepth) (left : e.x = .inl x) (right : e.y = .inl y)
    (ok : let n := subdivisions s.fineDepth
          let c := clip (subdivide I n) (.inl a₀) e.x q R
          Trial.Works c.metric (.inl a₀) s.fineDepth R (via n x y xs) (hops I n) e s ∧
          (∀ z ∈ route e.x e.y (via n x y xs), c.I.d c.x z ≤ c.B) ∧
          c.metric.d c.a e.y - c.metric.d c.a e.x = I.d a₀ y - I.d a₀ x) :
    ∃ w ∈ s.outputs I a₀ s.fineDepth R e,
      reward I x y xs ≤ reward I x y w ∧
      length I x y w ≤ 2*length I x y xs - (I.d a₀ y - I.d a₀ x) - R/4 := by
  let d := s.fineDepth
  let n := subdivisions d
  let J := subdivide I n
  let c := clip J (.inl a₀) e.x q R
  have hp : 0 < E := by omega
  obtain ⟨work,near,align⟩ := ok
  obtain ⟨time,clock⟩ := s.at_time hp pos me (e.region s c.metric c.a d R)
  have diam := s.local_diameter hp s.deep pos J (.inl a₀) e.x e.S e.x
  obtain ⟨ys,mem,pay⟩ := work.path ep s.deep pos (hops_pos I x n) diam time clock
  let zs := e.recover s c d R ys
  obtain ⟨re,le⟩ := work.recover c near ys pay
  change reward J e.x e.y (via n x y xs) ≤ reward J e.x e.y zs at re
  change length J e.x e.y zs ≤ 2*length J e.x e.y (via n x y xs) -
    (c.metric.d c.a e.y - c.metric.d c.a e.x) - R/4 at le
  rw [align,left,right] at le
  rw [left,right] at re
  unfold J at re le
  rw [via_reward] at re
  rw [via_length] at le
  obtain ⟨cost,gain⟩ := restore_any I n x y zs
  exact ⟨_,List.mem_map.mpr ⟨ys,mem,rfl⟩,Rat.le_trans re gain,Rat.le_trans cost le⟩

end Scales

end Orienteering.Discount.Carve
