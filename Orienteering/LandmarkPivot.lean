import Orienteering.LandmarkSwap
import Orienteering.LandmarkClipCount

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

variable {G J : Pairs V} {P : Prune.Region V → Prop} {α : Rat}

/-- The comparison path is not used in the test. In particular the
interior objective need not be computed to decide whether to use a reserve. -/
def pivot (I : Instance V) (r : Settings V) (D B : Rat) (f : Proposal V) :=
  let us := reserve I D f
  if 100*B ≤ score I (r.frames I) f.anchors us then us else []

theorem pivot_count (I : Instance V) (r : Settings V) (D B : Rat) (f : Proposal V) :
    let us := pivot I r D B f
    us.length ≤ f.trips.length + (arcs f.trips).length ∧
    (arcs us).length ≤ 3*(arcs f.trips).length := by
  have h := pieces_count I (10000*D) (arcs f.trips).length f.trips
  simp only [pivot,reserve]
  split
  · omega
  change 0 ≤ _ ∧ 0 ≤ _
  omega

theorem pivot_spec (rich : Rich I r pins es B f) (pos : 0 ≤ r.price)
    (zone : Narrow I r.zone D) (dp : 0 < D) (bp : 0 < B) :
    let ts := pivot I r D B f
    Rings r.zone f.anchors ts ∧
      (∀ q ∈ ts, total (metric I) q.arcs ≤ 10002*D) ∧
      100*B ≤ Loops.saving I (r.frames I) f.anchors (arcs ts) + insideCost I r es := by
  obtain ⟨l,h,g⟩ := reserve_spec rich pos zone dp bp
  simp only [pivot]
  split
  · next yes =>
    rw [frame_score pos] at yes
    have nn := inside_pos (I := I) pos es
    exact ⟨l,h,by grind⟩
  next no =>
    rw [frame_score pos] at no
    refine ⟨by simp [Rings],by simp,?_⟩
    rw [← frame_score pos,score]
    change 100*B ≤ profit I _ [] + _
    rw [profit_zero]
    grind

theorem to_pivot (rich : Rich I r pins es B f) (pos : 0 ≤ r.price)
    (zone : Narrow I r.zone D) (dp : 0 < D) (big : 50000000000000*D ≤ B)
    (fx : ∀ z ∈ pins, r.fixed z) (pin : r.fixed x)
    (ord : anc ⊆ f.anchors ∨ f.anchors ⊆ anc) (l : anc ⊆ pins)
    (g : Rings r.zone anc ts) (shorter : total (metric I) (arcs ts) ≤ B+2*D)
    (start : τ+20004*D ≤ Loops.saving I (r.frames I) anc (arcs ts))
    (room : τ+insideCost I r es ≤ 1000000000*D) :
    Through (Step I r.fixed (r.frames I) pins r.zone τ)
      (swap I (r.frames I) anc ts f.anchors (pivot I r D B f))
      (arcs ts) (arcs (pivot I r D B f)) := by
  obtain ⟨h,each,finish⟩ := pivot_spec rich pos zone dp (by grind)
  exact swap_spec (record I r.fixed pos).1 pin ord l rich.subset fx g h
    (by grind) (by grind) shorter each (by grind) (by grind)

end Orienteering.Discount.Landmark
