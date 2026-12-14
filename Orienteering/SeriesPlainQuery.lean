import Orienteering.SeriesRestrict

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


def terminals (x y v : V) := decide (v = x ∨ v = y)

def plainQuery (I : Instance V) (x y : V) (p : V → Bool) (g : Rat) (p₀ i j : Nat) :=
  queryOf (focused I x p) (terminals x y) (plainPlan x y) (bareScheme g)
    (plainLayout x y) 1 p₀ (back x p) i j y

theorem terminals_on (x y : V) (o : List V) :
    ∀ v, terminals x y v = true → v ∈ route x y o := by
  intro v t
  rcases of_decide_eq_true t with rfl | rfl
  · exact .head _
  exact .tail _ (List.mem_append.mpr (.inr (.head _)))

theorem plain_located (I : Instance V) (x y a b : V) (ports : List (Port V))
    (left : (labels I a b ports).vertex i₀ = x)
    (last : p y = true)
    (new : ∀ v, p v → v ∉ (labels I a b ports).past i₀ ∧ v ∈ (labels I a b ports).past i₁)
    (size : i₁ ≤ ports.length+1)
    (sub : (labels I a b ports).past i₀ ⊆ (labels I a b ports).past i₁) :
    Located (focused I x p) (plainPlan x y) I a b y (back x p) ports i₀ i₁ := by
  refine ⟨focused_pr I x p _ new,?_,?_,size,sub⟩
  · simp only [plainPlan,back,retract_first,left]
  simp only [plainPlan,back,retract,last,if_true]

theorem plain_shift (I : Instance V) (x y a : V) (last : p y = true) :
    shiftCost (focused I x p) (plainPlan x y) I a x y = Grid.step I a x y := by
  unfold shiftCost Grid.step
  change I.d (retract x p x) (retract x p y) - I.d (retract x p x) (retract x p x) - _ = _
  rw [retract_first,retract,if_pos last,I.diag]
  grind

structure Resolution (I : Instance V) (book : Book V) (g : Rat) (p₀ : Nat) : Prop where
  mesh : 0 ≤ book.mesh
  nn : 0 ≤ book.limit
  cover : book.limit ≤ (book.times:Rat)*book.mesh
  positive : 0 < g
  pp : 0 < p₀
  precision : Series.precision I [] book.mesh book.limit p₀ ≤ g

def plainCharge (I : Instance V) (x y : V) (η g bound : Rat) :=
  surcharge I.vertices.length (bareScheme g) (plainLayout x y) η 0 0 (2*g) bound

def controlledAt (I : Instance V) (book : Book V) (x y : V) (p : V → Bool)
    (o : List V) (g ε : Rat) :=
  let J := focused I x p
  let A := terminals x y
  ∀ l r, Consecutive book.grid l r →
    ∀ rows, Ledger J A l (run J A l).periods (run J A l).last rows →
      ∃ bound, Prune.Path.Control J.d (J.vertices.flatMap rows) x y o [] bound ∧
        plainCharge I x y book.mesh g bound ≤ ε


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
