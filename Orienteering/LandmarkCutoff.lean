import Orienteering.LandmarkShort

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


def short (I : Instance V) (r : Settings V) (B : Rat) (f : Proposal V) :=
  firstGood I (clear f.anchors (increments (r.frames I))) B (arcs f.trips).length f.trips

omit [DecidableEq V] in
theorem band_width (I : Instance V) (u : V) (w : Rat) :
    Narrow I (band I u w) (500*w) := by
  intro x y a c
  have dx : I.d u x ≤ 250*w := of_decide_eq_true a
  have dy : I.d u y ≤ 250*w := of_decide_eq_true c
  have le := I.triangle x u y
  rw [I.symm x u] at le
  grind

theorem shorten (rich : Rich I r pins es B f) (pos : 0 ≤ r.price) (zone : Narrow I r.zone D)
    (nn : 0 ≤ D) (bp : 0 < B) (big : 10000*D ≤ B) :
    Short I r.zone f.anchors (clear f.anchors (increments (r.frames I))) D B
      (insideCost I r es) (short I r B f) :=
  short_spec zone nn bp big (inside_pos pos _) rich.rings rich.gain (Nat.le_refl _)

structure Ordinary (I : Instance V) [DecidableEq V] (r : Settings V) (pins : List V)
    (D B : Rat) (es : Pairs V) (ts : List (Trip V)) : Prop where
  rings : Rings r.zone pins ts
  extra : Loops.Extra I r.fixed pins (accepts r.zone.allowed) (arcs ts)
  length : total (metric I) (arcs ts) ≤ B+2*D
  saving : 0 ≤ Loops.saving I (r.frames I) pins (arcs ts)
  room : 10000000000*D ≤ Loops.saving I (r.frames I) pins (arcs ts) + insideCost I r es

theorem extra_paths (I : Instance V) (h : Rings Z pins ts) (fx : ∀ z ∈ pins, A z) :
    Loops.Extra I A pins (accepts Z.allowed) (arcs ts) := by
  induction ts with
  | nil => exact .nil ..
  | cons q ts ih =>
    obtain ⟨p,_,_,path,legal⟩ := h q (.head _)
    have one : Loops.Piece I (accepts Z.allowed) q.src q.src (total (metric I) q.arcs) q.arcs :=
      ⟨path,fun e k => Bool.and_eq_true_iff.mp (legal e k),Rat.le_refl⟩
    exact (one.extra (fx _ p) p).join (ih (fun _ m => h _ (.tail _ m)))

theorem ordinary (rich : Rich I r pins es B f) (fixed : ∀ a ∈ pins, r.fixed a)
    (pos : 0 ≤ r.price) (zone : Narrow I r.zone D)
    (dp : 0 < D) (big : 50000000000000*D ≤ B) :
    Ordinary I r f.anchors D B es (short I r B f) := by
  have q := shorten rich pos zone (by grind) (by grind) (by grind)
  have low : 0 ≤ score I (r.frames I) f.anchors (short I r B f) := q.positive
  have room : B ≤ 5000*(score I (r.frames I) f.anchors (short I r B f) + insideCost I r es) := q.gain
  rw [frame_score pos] at low room
  exact ⟨q.legal,extra_paths I q.legal (fun a m => fixed _ (rich.subset m)),
    q.bounded,low,by grind⟩

end Orienteering.Discount.Landmark
