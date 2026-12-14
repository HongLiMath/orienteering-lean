import Orienteering.LandmarkCore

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

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}


namespace Guess

omit [DecidableEq V] in
theorem data_cap (g : Guess V) (c : Config) (I : Instance V) (x : V) (p : V → Bool)
    (limit : Rat) :
    Growth.upper (g.data c (Cuts.muted I p) x) limit ≤ Growth.upper I limit := by
  refine peak_le _ (Growth.peak_nonneg _ _) ?_
  intro z _
  have nz : 0 ≤ Growth.upper I limit := Growth.peak_nonneg _ _
  have high : (if 0 < I.w z then (limit+1) / I.w z else 0) ≤ Growth.upper I limit :=
    Growth.peak_ge (fun v => if 0 < I.w v then (limit+1) / I.w v else 0) (I.complete z)
  have alt : (g.data c (Cuts.muted I p) x).w z = I.w z ∨
      (g.data c (Cuts.muted I p) x).w z = 0 := by
    let w := if filterAt I x g.u c.width g.points z then (if p z then I.w z else 0) else 0
    change w = I.w z ∨ w = 0
    unfold w
    split <;> grind
  rcases alt with same | off
  · rw [same]; exact high
  rw [off,if_neg (fun h => Rat.lt_irrefl h)]
  exact nz

theorem larger (g : Guess V) (c : Config) (I : Instance V) (a x y : V) (p : V → Bool)
    (R limit : Rat) :
    top limit (c.jobs (Cuts.muted I p) x y) ≤ top limit (g.coreJobs c I a x y R) := by
  refine Rat.le_trans ?_ (top_bound limit (j := job I (fun _ => false)) (.tail _ (.head _)))
  unfold Config.jobs
  induction guesses (Cuts.muted I p) c.k with
  | nil => exact Growth.peak_nonneg _ _
  | cons q qs ih =>
    rw [List.map_cons,top]
    split
    · exact ih
    exact q.data_cap c I x p limit

end Guess

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
