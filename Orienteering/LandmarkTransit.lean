import Orienteering.LandmarkPivot
import Orienteering.LandmarkShift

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

open Growth.Completion
variable {r' : Settings V} {f' : Proposal V} {js : List Job} {limit : Rat}


def transit (I : Instance V) (r : Settings V) (t D B : Rat) (f f' : Proposal V) : Moves V :=
  let fs := r.frames I
  let a := pivot I r D B f
  swap I fs f.anchors (short I r B f) f.anchors a ++
  swap I fs f'.anchors (short I {r with price := t} B f') f.anchors a

def floorGain (I : Instance V) (r : Settings V) (D η : Rat) (es : Pairs V) :=
  1000000000*D - insideCost I r es - 12*Param.error I.vertices.length η

theorem transit_spec (g : Mix.Grid I r.fixed x r.price t η limit m js)
    (a : Rich I r pins es B f) (b : Rich I {r with price := t} pins es B f')
    (fixed : ∀ z ∈ pins, r.fixed z)
    (ord : f'.anchors ⊆ f.anchors ∨ f.anchors ⊆ f'.anchors)
    (zone : Narrow I r.zone D) (dp : 0 < D) (big : 50000000000000*D ≤ B) :
    Through (Step I r.fixed (r.frames I) pins r.zone (floorGain I r D η es))
      (transit I r t D B f f') (arcs (short I r B f))
      (arcs (short I {r with price := t} B f')) := by
  have lo := g.sides.1
  have hi := g.sides.2.2
  have old := ordinary a fixed lo zone dp big
  have new := ordinary b fixed hi zone dp big
  have nn := error_pos I.vertices.length g.mesh
  have room : floorGain I r D η es + insideCost I r es ≤ 1000000000*D := by
    unfold floorGain
    grind
  have first := to_pivot a lo zone dp big fixed g.fixed (.inl (fun _ h => h)) a.subset
    old.rings old.length (τ := floorGain I r D η es) (by
      have := old.room
      unfold floorGain
      grind) room
  let r₂ := {r with price := t}
  have h : insideCost I r₂ es ≤ insideCost I r es + 4*Param.error I.vertices.length η :=
    (shift g lo hi es).2
  have tr : Loops.saving I (r₂.frames I) f'.anchors (arcs (short I r₂ B f')) -
      8*Param.error I.vertices.length η ≤
      Loops.saving I (r.frames I) f'.anchors (arcs (short I r₂ B f')) :=
    Loops.transfer g new.extra.paths
  have second := to_pivot a lo zone dp big fixed g.fixed ord b.subset
    new.rings new.length (τ := floorGain I r D η es) (by
      have room₂ : 10000000000*D ≤ Loops.saving I (r₂.frames I) f'.anchors
        (arcs (short I r₂ B f')) + insideCost I r₂ es := new.room
      unfold floorGain
      grind) room
  exact first.append second.rev

end Orienteering.Discount.Landmark
