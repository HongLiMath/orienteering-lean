import Orienteering.LandmarkNeighborhood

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

theorem ball_fits (start : A b.x) (finish : A b.y) (gap : 0 < b.gaps.length)
    (pos : 0 ≤ l) (nn : 0 ≤ width) (u v : V) (ys : List V) :
    Fits I (active A u v ys) b l (500*width) (route u v ys)
      (jobAt I A l width u v ys).zone 0 (2*(500*width)) (fun _ => 0) (fun _ => 0) := by
  intro H closed
  have near (z : V) (onZ : onPath H z) : (jobAt I A l width u v ys).zone.allowed z := by
    obtain ⟨e,m,rfl | rfl⟩ := onZ
    · exact (closed.inside _ m).1
    exact (closed.inside _ m).2
  refine ⟨?_,closed.paths.anchored,?_⟩
  · intro e m
    have a : I.d u e.1 ≤ 250*width := of_decide_eq_true (closed.inside e m).1
    have c : I.d u e.2 ≤ 250*width := of_decide_eq_true (closed.inside e m).2
    exact (in_ball I A u v ys nn a c).merged pos (by grind)
  apply small_price (b := reroute b H) (δ := 500*width) (keep start u v ys)
    (keep finish u v ys) gap closed.net (by grind)
  · exact fun x y a c => job_narrow I A l width u v ys x y (near _ a) (near _ c)
  simp only [sum_zero,Rat.add_zero]
  exact Rat.le_refl

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
