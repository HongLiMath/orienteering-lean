import Orienteering.LandmarkPieces

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}

variable {w : Rat} {f : Proposal V} {rows : V → List (Prune.Atom V)}
open Prune.Path (steps)

open Growth.Completion.Restricted
variable {anc anc' : List V} {φ : Pairs V → Rat}


def reserve (I : Instance V) (D : Rat) (f : Proposal V) :=
  pieces I (10000*D) (arcs f.trips).length f.trips

omit [DecidableEq V] in
theorem Split.paid (p : Split I Z anc D κ ts us) (bs : List (Block V)) :
    2000 * profit I bs (arcs ts) ≤ 2000 * profit I bs (arcs us) + total (metric I) (arcs ts) := by
  have e : earned bs (arcs ts) ≤ earned bs (arcs us) := by
    apply earned_mono
    intro b hit
    obtain ⟨e,m,h⟩ := List.any_eq_true.mp hit
    exact List.any_eq_true.mpr ⟨e,p.cover m,h⟩
  have c := p.length
  unfold profit
  grind

theorem reserve_spec (rich : Rich I r pins es B f) (pos : 0 ≤ r.price)
    (zone : Narrow I r.zone D) (dp : 0 < D) (bp : 0 < B) :
    let us := reserve I D f
    Rings r.zone f.anchors us ∧
    (∀ q ∈ us, total (metric I) q.arcs ≤ 10002*D) ∧
    (100*B ≤ Loops.saving I (r.frames I) f.anchors (arcs us) ∨ 1000*B ≤ insideCost I r es) := by
  have g : Split I r.zone f.anchors D (10000*D) f.trips (reserve I D f) :=
    split_spec zone dp (Rat.le_refl) rich.rings (Nat.le_refl _)
  have h : 2000 * score I (r.frames I) f.anchors f.trips ≤
      2000 * score I (r.frames I) f.anchors (reserve I D f) + total (metric I) (arcs f.trips) :=
    g.paid _
  have length := delta_nn I (arcs f.trips)
  have gain := rich.gain
  rw [frame_score pos,frame_score pos] at h
  rw [frame_score pos] at gain
  refine ⟨g.good,fun q m => ?_,?_⟩
  · have := g.each q m
    grind
  grind

end Orienteering.Discount.Landmark
