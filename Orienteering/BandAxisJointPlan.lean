import Orienteering.BandAxisInsideBall

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Series.Landmarks (AllLight settingFor sampleQuota threshold)
variable {δ : Rat} {z₀ z₁ : Node V m} {fs : Pairs (Node V m)}


/-- The geometric choice of intervals and reversals can be made after
establishing this statement for the entire strip. -/
def CanPlan (c : Parameters) (I : Instance V) [DecidableEq V] (a : V)
    (g R δ : Rat) (p K : Nat) (fee : Rat) (vs : List V) :=
  ∀ x y es qs, Trail x y es → es ≠ [] → List.IsInfix (chain x es) vs →
    I.d x y ≤ δ → Band.Selection I a R (chain x es) qs → 2*qs.length+1 ≤ p →
    ∃ w, OneWindow c I a g x y qs es w K ∧ total (metric I) w.links ≤ fee

omit [DecidableEq V] in
theorem tiny_of_fine (tr : Trail x y es)
    (h : Cuts.Fine I g x (es.map Prod.snd)) : Tiny I g es := by
  induction tr with
  | nil => simp [Tiny]
  | cons _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|k
    · exact h.1
    exact ih h.2 _ k

theorem prepare_plans {p q E : Nat} (s : Carve.Scales p (Carve.variationFactor q) E)
    (ep : 0 < E) (tp : 0 < Carve.variationFactor q)
    (W M U F : Nat) (many : 0 < W)
    (light : AllLight I a R q h vs)
    (lim : Strip.Limited I a R vs) (pos : 0 < R)
    (seg : List.IsInfix (x::xs) vs) (sm : Strip.Small I a R (x::xs))
    (nd : (x::xs).Nodup)
    (wide : 4*δ+50*R ≤ (settingFor q h R).width)
    (count : s.samples+1 ≤ sampleQuota h) (fine : 12*R ≤ ((m+1:Nat):Rat)*s.mesh R)
    (rp : 0 < B₀)
    (cap : Strip.Limited (subdivide I m) (.inl a) B₀ (refined m (x::xs))) :
    CanPlan (params s W M U F) (subdivide I m) (.inl a) (s.mesh R) B₀ δ p
      s.maximum ((amount s:Rat)*s.mesh R) (refined m (x::xs)) := by
  intro u v es qs tr ne part width sel cnt
  have sp := short_samples light lim (Rat.le_of_lt pos) seg sm nd tr ne part width wide count
    (g := s.mesh R) (by rw [s.threshold_mesh]; exact Rat.le_refl)
  have small := fine_infix (expand_fine (strip_fine (Rat.le_of_lt pos)
    (limited_infix lim seg) sm fine)) part
  exact window_plan s ep tp pos W M U F many rp tr ne
    ((refined_once m nd).1.sublist part.sublist) (limited_infix cap part) sel cnt
    (tiny_of_fine tr small) sp

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
