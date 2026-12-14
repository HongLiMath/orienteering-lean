import Orienteering.LandmarkColumn
import Orienteering.SeriesRatesPoly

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


open Loops.Accuracy

def precisionFactor (N h : Nat) :=
  22*price N + adjust N (4*h+6*N+1) + endCost N + 4*(N*debit N)

theorem switch_bound (N k : Nat) (nn : 0 ≤ η) (time : 0 ≤ t) :
    extra N k η t 0 0 ≤ 16*t + (adjust N k:Rat)*η + (endCost N:Rat)*η := by
  have a := mul_pos (adjust N k) nn
  have b := mul_pos (endCost N) nn
  have c := adjust_eq N k η
  have d := endCost_eq N η
  unfold extra
  apply top_le
  · grind
  · simp only [Mix.rounding,Mix.allowance] at c ⊢
    grind
  simp only [edgeError] at d ⊢
  grind

theorem allowance_bound (N h : Nat) (nn : 0 ≤ η) (time : 0 ≤ t) :
    allowance N h t η ρ ≤ 24*ρ + 26*t - 1000000000*t + (precisionFactor N h:Rat)*η := by
  have a := switch_bound N (4*h+6*N+1) nn time
  unfold allowance
  rw [price_eq,debit_eq]
  simp only [precisionFactor,Rat.natCast_add,Rat.natCast_mul]
  grind

theorem room (N h : Nat) (nn : 0 ≤ η) (time : 0 ≤ t)
    (small : ρ ≤ 1000000*t) (fine : (precisionFactor N h:Rat)*η ≤ t) :
    allowance N h t η ρ + 900000000*t ≤ 0 := by
  have := allowance_bound (ρ := ρ) N h nn time
  grind

open Poly

theorem precision_poly {H₀ : Nat → Nat} (ok : Poly H₀) :
    Poly fun N => precisionFactor N (H₀ N) := by
  have e : Poly price := ((constant 3).times input).times input
  have c : Poly debit := (input.plus (constant 1)).plus ((constant 4).times e)
  have t : Poly timed := ((constant 6).times e).plus input
  have k := (((constant 4).times ok).plus ((constant 6).times input)).plus (constant 1)
  have a : Poly (fun N => early N (4*H₀ N+6*N+1)) :=
    (((constant 4).times (k.plus (constant 2))).times ((constant 2).times e)).plus
    (((constant 2).times (k.plus (constant 6))).times t)
  have base := (constant 4).times (input.times c)
  have sw : Poly (fun N => adjust N (4*H₀ N+6*N+1)) :=
    (base.plus ((constant 2).times a)).plus
      ((((constant 2).times k).plus (constant 4)).times ((constant 2).times e))
  have z : Poly endCost := (base.plus ((constant 4).times ((constant 2).times e))).plus
    ((constant 8).times e)
  exact ((((constant 22).times e).plus sw).plus z).plus base

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
