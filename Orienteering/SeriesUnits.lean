import Orienteering.SeriesBudget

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

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}

variable {g : Rat}

namespace Accuracy


def denominator (N : Nat) := 128*(N+1)*scale N
def times (N : Nat) := 12*(N+1)*denominator N
def rounds (N : Nat) := (2*N+1)*times N

def stepSize (I : Instance V) (R : Rat) :=
  Grid.unit I R / (scale I.vertices.length:Rat)
def extent (I : Instance V) (R : Rat) := (12*(Grid.size I:Rat))*R

theorem scale_pos (N : Nat) : 0 < scale N := Nat.succ_pos _

theorem den_pos (N : Nat) : 0 < denominator N :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (scale_pos N)

theorem times_pos (N : Nat) : 0 < times N :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (den_pos N)

theorem rounds_pos (N : Nat) : 0 < rounds N :=
  Nat.mul_pos (Nat.succ_pos _) (times_pos N)

omit [DecidableEq V] in
theorem step_eq (I : Instance V) (R : Rat) :
    (scale I.vertices.length:Rat)*stepSize I R = Grid.unit I R := by
  rw [stepSize,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (scale_pos I.vertices.length)))

omit [DecidableEq V] in
theorem den_eq (I : Instance V) (R : Rat) :
    (denominator I.vertices.length:Rat)*stepSize I R = R := by
  rw [denominator,Rat.natCast_mul,Rat.mul_assoc,step_eq,Rat.natCast_mul]
  exact Grid.unit_eq I R

omit [DecidableEq V] in
theorem step_pos (I : Instance V) (hp : 0 < R') : 0 < stepSize I R' := by
  apply Rat.not_le.mp
  intro hn
  have h := Rat.mul_le_mul_of_nonneg_left hn (Rat.natCast_nonneg (a := denominator I.vertices.length))
  rw [den_eq,Rat.mul_zero] at h
  grind

omit [DecidableEq V] in
theorem cover (I : Instance V) (R : Rat) :
    (times I.vertices.length:Rat)*stepSize I R = extent I R := by
  rw [times,Rat.natCast_mul,Rat.mul_assoc,den_eq,Rat.natCast_mul]
  rfl

omit [DecidableEq V] in
theorem allocations (I : Instance V) (hp : 0 < R') :
    (ordinary I.vertices.length:Rat)*stepSize I R' ≤ Grid.unit I R' ∧
    (switch I.vertices.length:Rat)*stepSize I R' ≤ Grid.unit I R' := by
  have nn : 0 ≤ stepSize I R' := by have := step_pos I hp; grind
  rw [← step_eq I R']
  constructor <;> apply Rat.mul_le_mul_of_nonneg_right _ nn <;>
    apply Rat.natCast_le_natCast.mpr <;> unfold scale <;> omega

end Accuracy


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
