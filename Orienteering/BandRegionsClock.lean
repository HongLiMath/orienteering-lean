import Orienteering.BandRegionsFund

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

namespace Regions
variable {M N : Nat}

def scale (M k : Nat) :=
  let p := M + (M+1+k+2)
  2*(M+(p*p+2*k))+1

def clock (M k : Nat) (α : Rat) := α/(scale M k : Rat)

theorem clock_exact (M k : Nat) (α : Rat) : (scale M k:Rat)*clock M k α = α := by
  rw [clock,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0 < scale M k from Nat.succ_pos _)))

theorem clock_pos (M k : Nat) (ap : 0 < α) : 0 < clock M k α := by
  apply Rat.not_le.mp
  intro bad
  have h := Rat.mul_le_mul_of_nonneg_left bad (Rat.natCast_nonneg (a := scale M k))
  rw [clock_exact,Rat.mul_zero] at h
  exact Rat.not_le.mpr ap h

omit [DecidableEq V] in
theorem scale_bound (left : anchors.length ≤ M) (right : d₀.groups.length ≤ M)
    (a : V) (cfg : Scheme V) :
    2*(anchors.length + cutoff cfg (pad a d₀ anchors cfg.large)) + 1 ≤ scale M cfg.large := by
  have h : (pad a d₀ anchors cfg.large).length ≤ M+(M+1+cfg.large+2) := by
    simp only [pad,List.length_append,List.length_replicate]
    omega
  have := Nat.mul_le_mul h h
  unfold cutoff scale
  dsimp only
  omega

omit [DecidableEq V] in
theorem reserve_time (left : anchors.length ≤ M) (right : d₀.groups.length ≤ M)
    (a : V) (cfg : Scheme V) (tp : 0 ≤ t) (cap : (scale M cfg.large:Rat)*t ≤ α) :
    t ≤ α ∧ 2*(((anchors.length + cutoff cfg (pad a d₀ anchors cfg.large):Nat):Rat)*t) ≤ α := by
  have h := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (scale_bound left right a cfg)) tp
  have nn := Rat.mul_nonneg
    (Rat.natCast_nonneg (a := anchors.length + cutoff cfg (pad a d₀ anchors cfg.large))) tp
  rw [Rat.natCast_add,Rat.natCast_mul] at h
  grind

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
