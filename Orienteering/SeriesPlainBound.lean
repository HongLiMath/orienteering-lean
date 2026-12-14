import Orienteering.SeriesPlainQuery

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


theorem plain_grids
    (query : plainQuery I x y p g p₀ i₀ i₁ ∈ book.queries)
    (sg : Resolution I book g p₀)
    (sub : ∀ v, p v → I.d x v ≤ book.limit)
    (pair : Consecutive book.grid l r) :
    Mix.Grid (focused I x p) (terminals x y) x l r book.mesh book.limit book.times book.tasks :=
  ⟨task_mem (J₀ := focused I x p) (flags := terminals x y) (plan := plainPlan x y)
    (scheme := bareScheme g) (layout := plainLayout x y) (restore := back x p)
    (n := 1) (p₀ := p₀) (i₀ := i₀) (i₁ := i₁) (y := y) query,
    pair,by simp [terminals],sg.mesh,sg.cover,focused_ball I x p sg.nn sub⟩

theorem short_control
    (query : plainQuery I x y p g p₀ i₀ i₁ ∈ book.queries)
    (sg : Resolution I book g p₀)
    (sub : ∀ v, p v → I.d x v ≤ book.limit)
    (last : p y = true)
    (room : plainCharge I x y book.mesh g (I.d x y) ≤ ε) (o : List V) :
    controlledAt I book x y p o g ε := by
  intro l r pair rows lg
  have grid := plain_grids query sg sub pair
  refine ⟨_,endpoint_control grid.sides.1 lg o [] x y,?_⟩
  have eq : (focused I x p).d x y = I.d x y := by
    change I.d (retract x p x) (retract x p y) = _
    rw [retract_first,retract,if_pos last]
  rw [eq]
  exact room

theorem plain_components
    (query : plainQuery I x y p g p₀ i₀ i₁ ∈ book.queries)
    (sg : Resolution I book g p₀)
    (ball : ∀ v, p v → I.d x v ≤ book.limit)
    (left : book.node I a b₀ i₀ = x)
    (all : ∀ v ∈ route x y o, p v = true)
    (new : ∀ v, p v → v ∉ (book.states I a b₀).past i₀ ∧ v ∈ (book.states I a b₀).past i₁)
    (size : i₁ ≤ book.ports.length+1)
    (sub : (book.states I a b₀).past i₀ ⊆ (book.states I a b₀).past i₁)
    (ctrl : controlledAt I book x y p o g ε)
    (budget : plainFee I book.mesh book.limit p₀ + save ≤ Grid.step I a x y) :
    Component I a b₀ book ε i₀ i₁ (reward I x y o) (referenceAt I a y (book.states I a b₀) i₀ i₁ o)
      0 save := by
  have last := all y (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have loc := plain_located I x y a b₀ book.ports left last new size sub
  have ok (l r : Rat) (pair : Consecutive book.grid l r) :=
    plain_interval (plain_grids query sg ball pair) (y := y) (by simp [terminals])
      sg.positive sg.pp sg.precision (terminals_on x y o) (ctrl l r pair)
  have src : (book.states I a b₀).vertex i₀ = x := left
  have result := local_component (o := o) (save := save) (book := book) query loc ok
    (by rw [src]; exact focused_reward I x y o all)
    (by rw [src]; change length (focused I x p) x y o ≤ length I x y o; rw [focused_length I x x y o all]; exact Rat.le_refl)
    (by
      rw [src,plain_shift I x y a last,plain_fees]
      simp only [plainLayout,Layout.gain,Rat.mul_zero]
      change plainFee I book.mesh book.limit p₀ + save ≤ 0 / 2 + Grid.step I a x y
      rw [Rat.div_def,Rat.zero_mul,Rat.zero_add]
      exact budget)
  dsimp only at result
  rw [src] at result
  exact result


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
