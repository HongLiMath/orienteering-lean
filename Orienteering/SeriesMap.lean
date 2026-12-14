import Orienteering.SeriesRealized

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


/-- Mapping an interval into the original metric may discard artificial
vertices or give credit for additional visits. A connector has no
remaining choices. -/
inductive Represents (I : Instance V) [DecidableEq V] (a : V) (e : DP.Arc V) :
    Rat → Rat → Rat → Prop where
  | link : Represents I a e e.credit e.cost e.cost
  | walk (x y : V) (o p : List V) (linkCost : Rat) (nonnegative : 0 ≤ linkCost) (F : Region V)
      (visited : Prune.Sub F (vertices x y p)) (credit : e.credit = rewardSet I F)
      (length_eq : e.cost = length I x y p + I.d a x - I.d a y + 2*linkCost) :
      Represents I a e (reward I x y o) (length I x y o - (I.d a y - I.d a x - linkCost)) 0

def mapsInto (I : Instance V) [DecidableEq V] (a : V) (N : Network V) (i j : Nat)
    (q ref fee : Rat) (e : DP.Arc V) :=
  ∃ w ∈ N.arcs, w.src = i ∧ w.dst = j ∧ e.credit ≤ w.credit ∧ w.cost ≤ e.cost ∧
    Represents I a w q ref fee

/-- An arithmetical identity used only after the actual arcs have
been selected and the sum of their costs has been bounded. -/
theorem Represents.line (h : Represents I a a₀ q₀ ref fee) :
    ∃ d : Line V, Verified I 0 0 d ∧ d.reference = ref ∧ d.connector = fee ∧
      d.slot = (⟨q₀,a₀.cost,a₀,a₀,[a₀]⟩ : DP.Slot V) := by
  cases h with
  | link =>
    let s : DP.Slot V := ⟨a₀.credit,a₀.cost,a₀,a₀,[a₀]⟩
    exact ⟨⟨s,a₀.cost,a₀.cost,0,0⟩,.connector rfl (.head _) rfl rfl rfl rfl rfl rfl,rfl,rfl,rfl⟩
  | walk x y o p linkCost _ F sub cr eq =>
    exact ⟨_,realized_ok I x y a o p linkCost a₀ F cr eq,rfl,rfl,rfl⟩

inductive Aligned (I : Instance V) [DecidableEq V] (a : V) (N : Network V) :
    Nat → Nat → List (Column V) → Rat → Rat → Prop where
  | nil (v : Nat) : Aligned I a N v v [] 0 0
  | cons {i j k : Nat} {d : Column V} {ds : List (Column V)}
      {x y f g : Rat} (here : ∀ e ∈ d.lines, mapsInto I a N i j d.target x f e)
      (rest : Aligned I a N j k ds y g) :
      Aligned I a N i k (d :: ds) (x+y) (f+g)

structure PlacedLines (I : Instance V) (N : Network V) (i j : Nat)
    (cols : List (Column V)) (ref fee : Rat) (es : List (DP.Arc V)) (ls : List (Line V)) : Prop where
  valid : ∀ d ∈ ls, Verified I 0 0 d
  ref_eq : total Line.reference ls = ref
  fee_eq : total Line.connector ls = fee
  quota : DP.target (ls.map Line.slot) = total Column.target cols
  reward : score es ≤ hi (ls.map Line.slot)
  cost : DP.base (ls.map Line.slot) ≤ DP.cost es
  joins : Program.Joins N i j (ls.map Line.slot)
  count : ls.length = cols.length

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
