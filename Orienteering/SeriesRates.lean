import Orienteering.SeriesPlainBound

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


/-- Integer coefficients of the terms linear in the mesh width. -/
def price (N : Nat) := 3*N*N
def debit (N : Nat) := N+1 + 4*price N
def timed (N : Nat) := 6*price N + N
def early (N k : Nat) := 4*(k+2)*(2*price N) + 2*(k+6)*timed N
def adjust (N k : Nat) := 4*(N*debit N) + 2*early N k + (2*k+4)*(2*price N)
def endCost (N : Nat) := 4*(N*debit N) + 4*(2*price N) + 8*price N

theorem price_eq (N : Nat) (η : Rat) :
    Param.error N η = (price N:Rat)*η := by
  rw [Param.error,price,Rat.natCast_mul]
  grind

theorem debit_eq (N : Nat) (η : Rat) :
    Param.charge N η = (debit N:Rat)*η := by
  simp only [Param.charge,debit,Rat.natCast_add,Rat.natCast_mul,price_eq]
  grind

theorem timed_eq (N : Nat) (η : Rat) :
    Timed.tolerance N η = (timed N:Rat)*η := by
  rw [Timed.tolerance,price_eq,timed,Rat.natCast_add,Rat.natCast_mul]
  grind

theorem early_eq (N k : Nat) (η : Rat) :
    Mix.allowance N k η 0 = (early N k:Rat)*η := by
  simp only [Mix.allowance,price_eq,timed_eq,early,Rat.natCast_add,Rat.natCast_mul]
  grind

theorem adjust_eq (N k : Nat) (η : Rat) :
    Mix.rounding N k η 0 = (adjust N k:Rat)*η := by
  simp only [Mix.rounding,price_eq,debit_eq,early_eq,adjust,Rat.natCast_add,Rat.natCast_mul]
  grind

theorem endCost_eq (N : Nat) (η : Rat) :
    edgeError N η 0 + 8*Param.error N η = (endCost N:Rat)*η := by
  simp only [edgeError,price_eq,debit_eq,endCost,Rat.natCast_add,Rat.natCast_mul]
  grind

end Accuracy


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
