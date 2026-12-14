import Orienteering.LandmarkPack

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


structure Proposal (V : Type) where
  anchors : List V
  trips : List (Trip V)

def better (I : Instance V) (fs : List (Frame V)) (pins : List V) (u : V) (out : Result V) :=
  if score I fs pins out.1 ≤ score I fs [u] out.2 then
    Proposal.mk [u] out.2
  else Proposal.mk pins out.1

omit [DecidableEq V] in
theorem balance {Δ h E Ω B d P x y X Y best : Rat}
    (f : Δ ≤ 28*x + 20*E + 14*d) (g : -E-d ≤ y)
    (p : x ≤ X) (q : y + 2*P ≤ Y)
    (cost : E ≤ Ω+P+B) (l : X ≤ best) (r : Y ≤ best)
    (len : h ≤ best+4*Δ+4*B+2*d) (nn : 0 ≤ Ω)
    (distance : 0 ≤ Δ) (bn : 0 ≤ B) (dn : 0 ≤ d) :
    Δ ≤ 48*best + 40*(Ω+B) + 34*d ∧
    Δ + h ≤ 1000*(best+Ω+B+d) := by
  have first : Δ ≤ 48*best + 40*(Ω+B) + 34*d := by grind
  exact ⟨first,by grind⟩

omit [DecidableEq V] in
theorem ample {Δ h B d gain Ω size : Rat}
    (bound : Δ + h ≤ 1000*(gain+Ω+B+d))
    (scale : 10000000*size + 1000*(B+d) ≤ Δ) :
    10000000*size + h ≤ 1000*(gain+Ω) := by grind

omit [DecidableEq V] in
theorem single_root (h : Rings Z pins (tour u v ts)) : Rings Z [u] (tour u v ts) := by
  intro t m
  obtain ⟨_,a,b,d,c⟩ := h t m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨.head _,a,b,d,c⟩

structure Good (I : Instance V) [DecidableEq V] (r : Settings V) (fs : List (Frame V))
    (pins : List V) (u v : V) (qs : Pairs V) (a : Proposal V) : Prop where
  anchors : a.anchors ⊆ pins
  rings : Rings r.zone a.anchors a.trips
  count : a.trips.length ≤ qs.length + 1
  size : (arcs a.trips).length ≤ 2*capSize I r qs + 1
  length : total (metric I) (arcs a.trips) ≤ score I fs a.anchors a.trips +
    4*direct I r qs + 2*I.d u v

theorem better_spec (a : Bounded I r pins u v qs out.1) (b : Bounded I r pins u v qs out.2)
    (start : u ∈ pins) (root : Rings r.zone [u] out.2)
    (g : profit I (r.blocks I) (arcs out.1) ≤ score I fs pins out.1)
    (h : profit I (r.blocks I) (arcs out.2) ≤ score I fs [u] out.2) :
    let y := better I fs pins u out
    Good I r fs pins u v qs y ∧ score I fs pins out.1 ≤ score I fs y.anchors y.trips ∧
      score I fs [u] out.2 ≤ score I fs y.anchors y.trips := by
  dsimp only [better]
  split
  · next le =>
    refine ⟨⟨by simpa using start,root,b.count,b.size,?_⟩,le,Rat.le_refl⟩
    have := b.length
    dsimp only; grind
  next gt =>
    refine ⟨⟨fun _ m => m,a.rings,a.count,a.size,?_⟩,Rat.le_refl,by dsimp only; grind⟩
    have := a.length
    dsimp only; grind

end Orienteering.Discount.Landmark
