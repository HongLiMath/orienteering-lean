import Orienteering.SeriesPlainPiece
import Orienteering.CutField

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

open Accuracy (Scaled stepSize extent times rounds)

variable {γ : Rat} {lo hi : List V} {J₀ : Instance V} {mask : V → Bool}


def ball (I : Instance V) (x : V) (limit : Rat) (v : V) :=
  decide (I.d x v ≤ limit)

def inBall (I : Instance V) (x : V) (limit : Rat) :=
  focused I x (ball I x limit)

def field (I : Instance V) (a x y : V) (γ limit : Rat) (lo hi : List V) :=
  Cuts.muted (inBall I x limit) (Cuts.available I a x y γ lo hi)

def core (I : Instance V) (a x y : V) (γ limit : Rat) :=
  Cuts.muted (inBall I x limit) (Cuts.middle I a x y γ)

theorem field_core (I : Instance V) (a x y : V) (γ limit : Rat) (lo hi : List V) :
    Cuts.muted (field I a x y γ limit lo hi) (Cuts.eraseAtEnds I a x y γ lo hi) =
      core I a x y γ limit :=
  Cuts.erase_eq ..

omit [DecidableEq V] in
theorem ball_bound (I : Instance V) (x : V) (nn : 0 ≤ limit) (v : V) :
    (inBall I x limit).d x v ≤ limit :=
  focused_ball I x _ nn (fun _ e => of_decide_eq_true e) v

omit [DecidableEq V] in
theorem ball_same (h : I.d x u ≤ limit) (e : I.d x v ≤ limit) :
    (inBall I x limit).d u v = I.d u v := by
  change I.d (retract x (ball I x limit) u) (retract x (ball I x limit) v) = _
  simp [retract,ball,h,e]

/-- A discarded vertex coincides with the first terminal. -/
theorem near_field (a : V) (lo hi : List V) (nn : 0 ≤ γ) (nonneg : 0 ≤ limit)
    (last : I.d x y ≤ limit) :
    Cuts.closeToEnds (field I a x y γ limit lo hi)
      (Cuts.eraseAtEnds I a x y γ lo hi) x y (50*γ) := by
  intro z m
  change (inBall I x limit).d x z ≤ _ ∨ (inBall I x limit).d y z ≤ _
  by_cases h : I.d x z ≤ limit
  · rw [ball_same (by rw [I.diag]; exact nonneg) h,ball_same last h]
    exact Cuts.erase_close I a x y γ lo hi z m
  left
  change I.d (retract x (ball I x limit) x) (retract x (ball I x limit) z) ≤ _
  rw [retract_first,retract,if_neg (by simp [ball,h]),I.diag]
  grind

def fieldQuery (I : Instance V) (a x y : V) (γ limit : Rat) (lo hi : List V)
    (g : Rat) (p₀ i j : Nat) :=
  queryOf (field I a x y γ limit lo hi) (terminals x y) (plainPlan x y)
    (bareScheme g) (plainLayout x y) 1 p₀ (back x (ball I x limit)) i j y


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
