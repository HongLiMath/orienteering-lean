import Orienteering.SeriesBuilder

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

variable {board : DP.Labels V} {offer : Proposal V} {ports : List (Port V)}
    {proposals : List (Proposal V)} {b₀ : V}

variable {Y₀ : Type} {restore : Y₀ → Option V} {source : Column Y₀}
    {initial : DP.Slot Y₀} {raw : DP.Arc Y₀} {commonPrice offset : Rat}

variable [DecidableEq Y₀] {J₀ : Instance Y₀} {u₀ w₀ : Y₀} {tr : List Y₀} {z' : V}
    {plan : Plan Y₀} {layout : Layout Y₀} {flags : Y₀ → Bool} {scheme : Scheme Y₀}

variable {book : Book V} {save : Rat} {o : List V} {indices : List Y₀}
  {walks₀ : Group Y₀ → Pairs Y₀} {inEdges : Pairs Y₀} {area₀ : Region Y₀}
  {anchors₀ points₀ : List Y₀} {left₀ right₀ : Gap.Slot Y₀ → Rat}


/-- The saving here is net of all per-interval errors. There is
one more allowance for the entire sequence of components. -/
def Component (I : Instance V) [DecidableEq V] (a b : V) (book : Book V) (ε : Rat)
    (i j : Nat) (quota ref fee save : Rat) :=
  ∃ c : Column V, Coherent book.grid (top book.limit book.tasks) ε c ∧
    c.target = quota ∧ c.base + save ≤ 2*ref - fee ∧
    ∀ e ∈ c.lines, mapsInto I a (book.network I a b) i j c.target ref fee e

theorem local_component
    (query : queryOf J₀ flags plan scheme layout n p₀ restore i₀ i₁ y ∈ book.queries)
    (loc : Located J₀ plan I a b₀ y restore book.ports i₀ i₁)
    (ok : ∀ l r, Consecutive book.grid l r →
      Interval J₀ flags plan scheme l r book.mesh book.limit t κ α δ β ε book.times n p₀ book.tasks
        anchors₀ points₀ indices inEdges layout left₀ right₀ walks₀ area₀)
    (eq : reward J₀ plan.x plan.y indices = reward I ((book.states I a b₀).vertex i₀) y o)
    (le : length J₀ plan.x plan.y indices ≤ length I ((book.states I a b₀).vertex i₀) y o)
    (saved : fees J₀ plan scheme anchors₀ points₀ layout left₀ right₀ book.mesh book.limit t p₀ +
      save ≤ layout.gain J₀/2 + shiftCost J₀ plan I a ((book.states I a b₀).vertex i₀) y) :
    let B := book.states I a b₀
    Component I a b₀ book ε i₀ i₁ (reward I (B.vertex i₀) y o) (referenceAt I a y B i₀ i₁ o) 0 save := by
  obtain ⟨pick,h⟩ := column ok
  let B := book.states I a b₀
  let offset := 2*stepAfter I a y B i₁ + shiftCost J₀ plan I a (B.vertex i₀) y
  refine ⟨_,h.project restore offset,eq,?_,?_⟩
  · simp only [projectColumn,baseline,regular,referenceAt,offset,shiftCost,B] at saved ⊢
    grind
  intro e me
  obtain ⟨raw,m,rfl⟩ := List.mem_map.mp me
  have target := loc.insert (included query m) (form_whole m) ((whole_size ok).2 _ m) o
  dsimp only at target
  unfold Book.states at eq
  rw [← eq] at target
  exact target

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
