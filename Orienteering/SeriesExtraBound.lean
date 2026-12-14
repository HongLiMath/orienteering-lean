import Orienteering.SeriesFunds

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

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}


theorem rounding_mono {i j : Nat} (le : i ≤ j) (N : Nat) (nn : 0 ≤ η) (t : Rat) :
    Mix.rounding N i η t ≤ Mix.rounding N j η t := by
  have e := error_pos N nn
  have tol : 0 ≤ Timed.tolerance N η := by
    have v := Rat.mul_nonneg nn (show (0:Rat) ≤ (N:Rat) from Rat.natCast_nonneg)
    unfold Timed.tolerance
    grind
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) e
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) tol
  unfold Mix.rounding Mix.allowance
  grind

theorem extra_mono {i j : Nat} (le : i ≤ j) (N : Nat) (nn : 0 ≤ η) (t α κ : Rat) :
    extra N (i+6*N+1) η t α κ ≤ extra N (j+6*N+1) η t α κ := by
  have k := extra_le N (j+6*N+1) η t α κ nn
  exact greatest_le k.1 (Rat.le_trans (rounding_mono (by omega) N nn t) k.2.1) k.2.2.1

def overhead (N h : Nat) (η t α κ : Rat) :=
  upper (extra N (h+6*N+1) η t α κ) (extra N (h+6*N+1) η t κ κ) + 16*Param.error N η

theorem cost_le {i j : Nat} (le : i ≤ j) (N : Nat) (nn : 0 ≤ η) (t α κ : Rat) :
    extra N (i+6*N+1) η t α κ + 8*Param.error N η ≤ overhead N j η t α κ ∧
    extra N (i+6*N+1) η t κ κ + 16*Param.error N η ≤ overhead N j η t α κ := by
  have := extra_mono le N nn t α κ
  have := extra_mono le N nn t κ κ
  have := error_pos N nn
  unfold overhead upper
  split <;> grind

def tall (N : Nat) (d : Layout V) (cfg : Scheme V) :=
  height N d.units d.transitions.length cfg.small

include c in
theorem edge_le (cfg : Scheme V) :
    (runPaths I A r limit n p₀ d₀).length ≤ tall I.vertices.length d₀ cfg :=
  Nat.le_trans c.sizes.2.1 (Nat.le_add_right ..)

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
