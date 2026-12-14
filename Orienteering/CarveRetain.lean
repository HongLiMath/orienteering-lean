import Orienteering.CarveEntryCount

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


def outputCost (M B K E q n N : Nat) := Precision.lineBound M B K E q (nodes n N)

theorem cost_poly (M B K E q n : Nat) : Poly (outputCost M B K E q n) :=
  composed (f := Precision.lineBound M B K E q) (g := nodes n)
    (Precision.lines_poly M B K E q) (node_poly n)

abbrev outputBound := outputCost s.maximum s.budget s.diameter E q (subdivisions s.fineDepth)

/-- A bound on the number of entries kept per trial. -/
def retainedPaths (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions s.fineDepth))) :=
  (s.outputs I a s.fineDepth R e).take (s.outputBound I.vertices.length)

theorem output_poly : Poly s.outputBound :=
  cost_poly s.maximum s.budget s.diameter E q (subdivisions s.fineDepth)

theorem retained_count (I : Instance V) (a : V) (R : Rat)
    (e : Trial (Node V (subdivisions s.fineDepth))) :
    (s.retainedPaths I a R e).length ≤ s.outputBound I.vertices.length := by
  rw [retainedPaths,List.length_take]
  exact Nat.min_le_left _ _

end

variable (s : Scales 3 (variationFactor q) E)
theorem retained (ep : 256 ≤ E) (pos : 0 < R)
    {e : Trial (Node V (subdivisions s.fineDepth))}
    (me : e ∈ s.trials I s.fineDepth) (left : e.x = .inl x) (right : e.y = .inl y)
    (ok : let n := subdivisions s.fineDepth
          let c := clip (subdivide I n) (.inl a₀) e.x q R
          Trial.Works c.metric (.inl a₀) s.fineDepth R (via n x y xs) (hops I n) e s ∧
          (∀ z ∈ route e.x e.y (via n x y xs), c.I.d c.x z ≤ c.B) ∧
          c.metric.d c.a e.y - c.metric.d c.a e.x = I.d a₀ y - I.d a₀ x) :
    ∃ w ∈ s.retainedPaths I a₀ R e,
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
  have size := work.line_count ep s.deep pos (hops_pos I x n) diam time clock
  have enough : (s.outputs I a₀ s.fineDepth R e).length ≤ s.outputBound I.vertices.length := by
    rw [outputs,List.length_map]
    have eq : c.metric.vertices.length = nodes n I.vertices.length := all_length I n
    rw [eq] at size
    exact size
  rw [retainedPaths,List.take_of_length_le enough]
  exact s.returned ep pos me left right ⟨work,near,align⟩

end Scales

end Orienteering.Discount.Carve
