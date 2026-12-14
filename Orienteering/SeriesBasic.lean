import Orienteering.SeriesBorder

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


theorem direct_component (x y : V) (o p : List V) (ε : Rat)
    (m : (⟨i₀,i₁,.walk y p⟩ : Proposal V) ∈ book.fixed)
    (size : i₁ ≤ book.ports.length+1) (start : book.node I a b₀ i₀ = x)
    (sub : (book.states I a b₀).past i₀ ⊆ (book.states I a b₀).past i₁)
    (gain : reward I x y o ≤ value I (fresh (book.states I a b₀) i₀ i₁ (route x y p)))
    (cost : length I x y p + (I.d a y - I.d a x) + save ≤ 2*length I x y o) :
    Component I a b₀ book ε i₀ i₁ (reward I x y o)
      (referenceAt I a y (book.states I a b₀) i₀ i₁ o) 0 save := by
  subst x
  let B := book.states I a b₀
  let x := B.vertex i₀
  let e := emitAt I a B ⟨i₀,i₁,.walk y p⟩
  let q := reward I x y o
  let f := stepAfter I a y B i₁
  have mem : e ∈ (book.network I a b₀).arcs :=
    in_networkAt (List.mem_append.mpr (.inl m)) (acceptable.mpr ⟨size,sub⟩)
  have high : q ≤ e.credit := gain
  refine ⟨⟨q,e.cost,[e],fun _ => e⟩,⟨?_,high⟩,rfl,?_,?_⟩
  · intro l r pair
    have pos : 0 ≤ 4*l :=
      Rat.mul_nonneg (by decide) (grid_price book.tasks book.limit book.mesh book.times _ _ pair)
    have := Rat.mul_nonneg pos (show 0 ≤ e.credit-q by grind)
    have le : e.cost ≤ e.cost + 4*l*(e.credit-q) := by grind
    exact ⟨.head _,.head _,le,le,pos,.stop _⟩
  · change length I x y p + I.d a x - I.d a y + 2*f + save ≤
      2*(length I x y o - (I.d a y - I.d a x - f)) - 0
    change length I x y p + (I.d a y - I.d a x) + save ≤ 2*length I x y o at cost
    grind
  intro z mz
  obtain rfl := List.mem_singleton.mp mz
  exact ⟨e,mem,rfl,rfl,Rat.le_refl,Rat.le_refl,.walk x y o p f (Grid.step_nonneg ..)
    (fun z => z ∈ fresh B i₀ i₁ (route x y p)) (fun _ m => (fresh_mem.mp m).1)
    (Strip.same_value ..) rfl⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
