import Orienteering.LandmarkQuota
import Orienteering.CutUniform

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}


/-- The same fixed vertices are used for every multiplier. -/
def active (A : V → Bool) (u v : V) (ys : List V) : V → Bool :=
  fun z => A z || decide (z ∈ route u v ys)

theorem center (A : V → Bool) (u v : V) (ys : List V) :
    active A u v ys u := Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (.head _)))

theorem keep (a : A x) (u v : V) (ys : List V) : active A u v ys x :=
  Bool.or_eq_true_iff.mpr (.inl a)

theorem in_ball (I : Instance V) (A : V → Bool) (u v : V) (ys : List V)
    (nn : 0 ≤ width) (a : I.d u x ≤ 250*width) (b : I.d u y ≤ 250*width) :
    Cuts.Together I (active A u v ys) (500*width) x y :=
  .trans (.symm (.ball (center A u v ys) (by grind))) (.ball (center A u v ys) (by grind))


/-- Keeping these pairs on one side protects the entire local zone,
including the vertices that may occur only in an intermediate walk. -/
def protect (I : Instance V) (u : V) (width : Rat) :=
  (I.vertices.filter (ball I u (250*width))).map fun z => (u,z)

theorem protect_all (cut : ∀ e ∈ protect I u width, p e.1 = p e.2)
    (z : V) (m : (jobAt I A l width u v ys).zone.allowed z) : p u = p z :=
  cut (u,z) (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨I.complete z,m⟩,rfl⟩)

theorem protect_join (nn : 0 ≤ width) (A : V → Bool) (u v : V) (ys : List V) :
    Cuts.Covered I (active A u v ys) (500*width) (protect I u width) := by
  intro e m
  obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
  have d : I.d u z ≤ 250*width := of_decide_eq_true (List.mem_filter.mp k).2
  exact .ball (center A u v ys) (by dsimp only; grind)

theorem central_join (nn : 0 ≤ width) (mid : Central I u width es) (A : V → Bool) (v : V)
    (ys : List V) : Cuts.Covered I (active A u v ys) (500*width) es := by
  intro e m
  obtain ⟨a,b⟩ := mid e m
  exact in_ball I A u v ys nn (by grind) (by grind)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
