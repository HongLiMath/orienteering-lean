import Orienteering.BitsInteger
import Orienteering.BitsPeriods
import Orienteering.BandAxisZoneSolver

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

open Growth.Param Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable [DecidableEq V] {tree : Wood V}
variable {A : V → Bool} {lam L : Rat} {Z : Zone V}

def growthBits (n b j : Nat) := inputBits n b + j + 2*(5*(3*n))

theorem Raw.moves (h : Raw b I) (A : V → Bool) (a : Size j lam) :
    ∀ f ∈ (Growth.run I A lam).periods, Size (growthBits I.vertices.length b j) f.move.1 := by
  obtain ⟨D,p,d,trace⟩ := h.growth A a
  intro f mem
  exact (trace.stages f mem).2.size p d

theorem Raw.increments (h : Raw b I) (A : V → Bool) (a : Size j lam) :
    ∀ r ∈ Discount.increments (Growth.run I A lam).periods,
      Size (growthBits I.vertices.length b j) r.weight := by
  intro r hr
  obtain ⟨f,m,q⟩ := List.mem_flatMap.mp hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp q
  simp only [piece,Discount.nonnegative,Growth.State.increase]
  split
  · split
    · exact h.moves A a f m
    · exact Size.zero _
  · exact Size.zero _

def zoneBlocks (I : Instance V) (A : V → Bool) (lam : Rat) (Z : Zone V)
    (qs : List (V × V)) (j : Nat) :=
  (readBlocks I Z qs (Growth.Meter.evaluate I A lam).out.periods j).out

theorem Raw.blocks (h : Raw b I) (A : V → Bool) (a : Size k lam) (pos : 0 ≤ lam)
    (Z : Zone V) (qs : List (V × V)) (j : Nat) :
    let vs := zoneBlocks I A lam Z qs j
    vs.length ≤ frameRoom I.vertices.length ∧
    ∀ r ∈ vs, Size (growthBits I.vertices.length b k) r.weight := by
  simp only [zoneBlocks,readBlocks_eq,Growth.Meter.evaluate_eq,Zone.pool,Discount.eligible]
  constructor
  · exact Nat.le_trans (List.length_filter_le ..)
      (Nat.le_trans (List.length_filter_le ..) (frame_room I A pos))
  · intro r mem
    exact h.increments A a r (List.mem_filter.mp (List.mem_filter.mp mem).1).1

end Orienteering.Bits
