import Orienteering.GapBands

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}


structure Ready (I : Instance V) (g : Slot V) (es : Pairs V) (save : Rat) : Prop where
  cross : Crossing I g es
  price : ∀ u v, g.low u → g.high v → Link I (part g es) u v →
    save + I.d g.l u + I.d v g.r ≤ I.d u v

def patch (I : Instance V) (g : Slot V) (es : Pairs V) :=
  let uv := pair I g es
  let q := part g es
  (uv.2,g.r) :: (g.l,uv.1) :: carve I uv.1 uv.2 q q.length

theorem patch_size (I : Instance V) (g : Slot V) (es : Pairs V) :
    (patch I g es).length ≤ (part g es).length + 2 := by
  simp only [patch,List.length_cons]
  have le := (carve_size I (pair I g es).1 (pair I g es).2 (part g es) (part g es).length).length_le
  omega

theorem patch_spec (ok : Ready I g es fee) :
    Toggle g.l g.r (part g es) (patch I g es) ∧
    total (metric I) (patch I g es) + fee ≤ total (metric I) (part g es) := by
  obtain ⟨a,b,c⟩ := pair_ok ok.cross
  have bound := ok.price _ _ a b c
  obtain ⟨p,w⟩ := carve_spec (Nat.le_refl _) c
  let uv := pair I g es
  let q := part g es
  let rs := carve I uv.1 uv.2 q q.length
  constructor
  · have pre := (add q g.l uv.1).trans (p.prepend [(g.l,uv.1)])
    exact pre.trans (add ((g.l,uv.1) :: rs) uv.2 g.r)
  change total (metric I) ((uv.2,g.r)::(g.l,uv.1)::rs) + fee ≤ _
  rw [total,total]
  change I.d uv.2 g.r + (I.d g.l uv.1 + total (metric I) rs) + fee ≤ total (metric I) q
  dsimp only [rs,uv,q]
  grind

def Apart (es : Pairs V) (g k : Slot V) :=
  ∀ e ∈ es, usable k e → ¬ usable g e

omit [DecidableEq V] in
theorem unchanged_part (sep : Apart es g k) : part k (restOf g es) = part k es := by
  unfold part restOf
  rw [List.filter_filter]
  apply List.filter_congr
  intro e me
  by_cases hit : usable k e
  · simp [hit,sep _ me hit]
  simp [hit]

theorem Ready.later (ok : Ready I k es fee) (sep : Apart es g k) :
    Ready I k (restOf g es) fee := by
  constructor
  · unfold Crossing
    rw [unchanged_part sep]
    exact ok.cross
  rw [unchanged_part sep]
  exact ok.price


end Gap

end Orienteering.Discount
