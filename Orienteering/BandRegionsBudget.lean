import Orienteering.BandRegionsResolve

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

/-- Charge this much for a piece with no windows. -/
def shareOf (N : Nat) (α : Rat) := α / ((N+1:Nat):Rat)

theorem share_eq (N : Nat) (α : Rat) : ((N+1:Nat):Rat)*shareOf N α = α := by
  rw [shareOf,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _)))]

theorem share_nn (N : Nat) (ap : 0 ≤ α) : 0 ≤ shareOf N α := by
  apply Rat.not_lt.mp
  intro neg
  have h := Rat.mul_lt_mul_of_pos_left neg (Rat.natCast_pos.mpr (Nat.succ_pos N))
  rw [share_eq,Rat.mul_zero] at h
  exact Rat.not_lt.mpr ap h

open Carve.Precision
theorem grid_share (N M k : Nat) (ap : 0 < α) (he : η = Carve.Precision.unit N M k α) :
    2*η+4*((N:Rat)*Param.charge N η) ≤ shareOf N α := by
  have np := Rat.le_of_lt (he.symm ▸ unit_pos N M k ap : 0 < η)
  have le : (N+1)*(2 + 4*(N*Accuracy.debit N)) ≤ Carve.Precision.factor N M k :=
    by unfold Carve.Precision.factor; omega
  have bound := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) np
  have eq : (Carve.Precision.factor N M k:Rat)*η = α := by rw [he,unit_eq]
  rw [eq,Rat.natCast_mul,Rat.mul_assoc,Rat.natCast_add (a := 2),Rat.natCast_mul,Rat.natCast_mul] at bound
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.succ_pos N))
  rw [share_eq,Accuracy.debit_eq]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg) bound
  grind

omit [DecidableEq V] in
theorem thin_fee {M k : Nat} (ap : 0 < α) (nn : 0 ≤ η)
    (he : η = Carve.Precision.unit I.vertices.length M k α)
    (le : limit ≤ (m:Rat)*η) (ng : d₀.groups = []) (nl : d₀.transitions = [])
    (zero : t = 0) (cfg : Scheme V) (anchors points : List V) (b : Plan V)
    (L R : Gap.Slot V → Rat) :
    fees I b cfg anchors points d₀ L R η limit t (Carve.Precision.rounds I.vertices.length m) ≤
      total L b.gaps + total R b.gaps + shareOf I.vertices.length α := by
  have small := round_cost nn le I.vertices.length
  have pay := grid_share _ _ _ ap he
  simp only [fees,allowanceAt,precision,ng,nl,zero,total,List.length_nil,Rat.mul_zero,
    show ((0:Nat):Rat) = 0 by rfl,Rat.zero_mul]
  grind

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
