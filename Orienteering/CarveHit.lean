import Orienteering.CarveSolve

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Prune.Path Refine Growth.Cuts Growth.Completion.Restricted.Series.Landmarks

variable {R : Rat} {q d E : Nat} {a₀ : V} {vs : List V}

def boundAt (I : Instance V) (x : V) := total (I.d x) I.vertices

omit [DecidableEq V] in
theorem boundAt_le (I : Instance V) (x y : V) : I.d x y ≤ boundAt I x :=
  one_le I.vertices (fun v _ => I.nonneg x v) (I.complete y)

structure Chosen (I : Instance V) (a₀ x y : V) (xs : List V)
    (s : Scales 3 (variationFactor q) E) (d : Nat) (R : Rat)
    (w : Plan (Node V (Scales.subdivisions d))) : Prop where
  bad : Grid.bad I a₀ (x,y)
  dist : I.d x y = R
  valid :
    let n := Scales.subdivisions d
    let J := subdivide I n
    Valid J (s.mesh R) (Scales.tolerance E R) (s.limit R) s.D s.H (hops I n) s.maximum
      (.inl x) (.inl y) [(.inl x,.inl y)] (steps (.inl x) (.inl y) (via n x y xs)) w
  cheap : total (metric (subdivide I (Scales.subdivisions d))) w.links ≤ Scales.tolerance E R

theorem choose_maximum (s : Scales 3 (variationFactor q) E)
    (wide : 2 ≤ q) (deep : s.depth ≤ d) (ep : 0 < E)
    (nd : vs.Nodup) (hi : Grid.Maximum I a₀ (Grid.pairs vs) R)
    (light : AllLight I a₀ R q d vs) :
    ∃ x y xs, List.IsInfix (route x y xs) vs ∧
      ∃ w ∈ proposals (subdivide I (Scales.subdivisions d)) s.maximum,
        Chosen I a₀ x y xs s d R w := by
  obtain ⟨x,y,xs,sub,sm,close,bad,eq⟩ := maximum_window hi
  have pos := (Grid.Maximum.guessed I hi).2
  have big : 3*R ≤ (settingFor q d R).width := by
    have le : 3 ≤ q+1 := by omega
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) (Rat.le_of_lt pos)
  have center := fun z m => Rat.le_trans (close z m) big
  obtain ⟨w,m,ok,cheap⟩ := s.window deep ep light sub sm center pos hi.bound
    (reverse_whole x y xs) (Nat.le_refl 3)
  have simple : (route x y xs).Nodup := nd.sublist sub.sublist
  exact ⟨x,y,xs,sub,w,m,bad,eq,ok.more (fits_hops I _ simple),cheap⟩

variable {s : Scales 3 (variationFactor q) E}
    {w : Plan (Node V (Scales.subdivisions d))}
    (chosen : Chosen I a₀ x y xs s d R w)

include chosen in
theorem Chosen.run (Z : List (Node V (Scales.subdivisions d)))
    (A : Node V (Scales.subdivisions d) → Bool) (pins : w.pins ⊆ Z)
    (fix : ∀ u ∈ Z, A u) (first : A (.inl x)) {lam : Rat} (pos : 0 ≤ lam)
    {p : Nat} (pp : 0 < p) :
    let n := Scales.subdivisions d
    let J := subdivide I n
    let js := w.groups J (s.mesh R) s.D s.H Z
    let H := routed J A lam (boundAt J (.inl x)) (hops I n) p js w.links
    2*(I.d a₀ y - I.d a₀ x) + R ≤ 2*total (metric J) H := by
  obtain ⟨walks,service⟩ := chosen.valid.serve Z A pins fix
  have bad : Grid.bad (subdivide I (Scales.subdivisions d)) (.inl a₀) (.inl x,.inl y) := by
    simp only [Grid.bad,Refine.original]
    exact chosen.bad
  have result := service.reversal bad first pos (boundAt_le _ _) pp
  dsimp only at result ⊢
  rw [Refine.original,Refine.original,Refine.original,chosen.dist] at result
  exact result

end Orienteering.Discount.Carve
